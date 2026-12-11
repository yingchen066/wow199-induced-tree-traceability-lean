/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.ChvatalErdos
public import WOW199.ClawFreeP5Free
public import WOW199.ClawFreeP6Free

/-!
# Complete All-`κ` Claw-Free Resolution of WOWII #199 & Unconditional Zhan–Ryjáček `κ ≥ 7` Hamiltonicity

This file proves:
1. `WOW199.IsPkFree`, `WOW199.isPkFree_of_tree_le`, and `WOW199.isPkFree_localComplete`: general
   induced-path freeness and preservation under Ryjáček local completion.
2. `WOW199.clawFree_sevenConnected_isHamiltonian`: **Unconditional Zhan–Ryjáček (1991/1997)
   Theorem** — every 7-connected finite claw-free graph is Hamiltonian (no `tree(G)` hypothesis).
3. `WOW199.wow199_clawFree_isHamiltonian`: Complete resolution of WOWII Conjecture 199
   (Hamiltonicity) for all claw-free graphs with `2 ≤ vertexConnectivity G`.
4. `WOW199.wow199_clawFree_complete`: Complete resolution of WOWII Conjecture 199 (traceability)
   for all connected nontrivial claw-free graphs (`κ ≥ 1`).

The proof is completely self-contained, built from:
- Ryjáček local-completion closure and root graph `rootGraph H`,
- Core multigraph `F₂` (deleting degree-1 leaves and suppressing degree-2 vertices of `rootGraph H`),
- Self-contained Nash-Williams–Tutte 2-edge-disjoint spanning tree packing,
- Jaeger leaf-peeling parity collapsibility and collapsible contraction reflection,
- Hierholzer's Eulerian circuit theorem and Harary–Nash-Williams lifting to `H.IsHamiltonian`,
- Unconditional `κ ≥ 7` degree-sum discharging (Zhan–Ryjáček), and
- Collapsible reduction of 3-edge-connected `P₁₀`-free multigraphs (resolving `κ ∈ {4, 5, 6}`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: General `IsPkFree`, Preservation Under `localComplete`, and `rootGraph` Path Bound -/

/-- `G` is `P_m`-free (contains no induced path on `m` vertices). -/
def IsPkFree {α : Type*} (G : SimpleGraph α) (m : ℕ) : Prop :=
  ∀ f : Fin m → α,
    Function.Injective f →
    (∀ i j : Fin m, G.Adj (f i) (f j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) →
    False

/-- An induced `P_m` yields an induced tree of size `m`, so `largestInducedTreeSize G < m`
implies `IsPkFree G m`. -/
lemma isPkFree_of_tree_le {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {m : ℕ}
    (ht : largestInducedTreeSize G < m) : IsPkFree G m := by
  intro f hfinj hfadj
  have hm0 : 0 < m := by omega
  have hprefix : ∀ (r : ℕ) (hr : r < m),
      (G.induce (((Finset.univ.filter fun i : Fin m => i.1 ≤ r).image f : Finset α) : Set α)).IsTree := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hset : (Finset.univ.filter fun i : Fin m => i.1 ≤ 0).image f = {f ⟨0, hr⟩} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have : i = ⟨0, hr⟩ := Fin.ext (by dsimp; omega)
          rw [this]
        · rintro rfl
          exact ⟨⟨0, hr⟩, le_rfl, rfl⟩
      rw [hset]
      exact isTree_induce_singleton G (f ⟨0, hr⟩)
    | succ r ih =>
      intro hr
      have hT := ih (by omega)
      set S : Finset α := (Finset.univ.filter fun i : Fin m => i.1 ≤ r).image f
      have hins : (Finset.univ.filter fun i : Fin m => i.1 ≤ r + 1).image f =
          insert (f ⟨r + 1, hr⟩) S := by
        ext x
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases heq : i.1 = r + 1
          · left; congr 1; exact Fin.ext heq
          · right; exact ⟨i, by omega, rfl⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨⟨r + 1, hr⟩, le_rfl, rfl⟩
          · exact ⟨i, by omega, rfl⟩
      rw [hins]
      refine isTree_induce_insert_of_unique_adj (a := f ⟨r, by omega⟩) hT ?_ ?_ ?_ ?_
      · intro hmem
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
        have hi' : i.1 ≤ r := (Finset.mem_filter.mp hi).2
        have : i = ⟨r + 1, hr⟩ := hfinj heq
        have := congrArg Fin.val this
        dsimp at this; omega
      · exact Finset.mem_image.mpr ⟨⟨r, by omega⟩, by simp, rfl⟩
      · exact (hfadj ⟨r + 1, hr⟩ ⟨r, by omega⟩).mpr (Or.inr rfl)
      · intro b hb hadj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
        have hi' : i.1 ≤ r := (Finset.mem_filter.mp hi).2
        have hstep := (hfadj ⟨r + 1, hr⟩ i).mp hadj
        dsimp at hstep
        have : i = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]
  have hTall := hprefix (m - 1) (by omega)
  have hfull : (Finset.univ.filter fun i : Fin m => i.1 ≤ m - 1).image f = Finset.univ.image f := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [hfull] at hTall
  have hcard : (Finset.univ.image f).card = m := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hle := card_le_largestInducedTreeSize hTall
  omega

/-- Ryjáček local completion preserves `P_m`-freeness for every `m`. -/
lemma isPkFree_localComplete {α : Type*} {G : SimpleGraph α} {m : ℕ}
    (v : α) (hpk : IsPkFree G m) : IsPkFree (localComplete G v) m := by
  intro f hfinj hfadj
  by_cases hall : ∀ (k : ℕ) (hk : k + 1 < m), G.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩)
  · refine hpk f hfinj (fun i j => ?_)
    constructor
    · intro h
      exact (hfadj i j).mp (le_localComplete G v h)
    · rintro (h | h)
      · have hk : i.1 + 1 < m := by omega
        have hj : j = ⟨i.1 + 1, hk⟩ := Fin.ext h.symm
        rw [hj]
        exact hall i.1 hk
      · have hk : j.1 + 1 < m := by omega
        have hi : i = ⟨j.1 + 1, hk⟩ := Fin.ext h.symm
        rw [hi]
        exact (hall j.1 hk).symm
  · push Not at hall
    obtain ⟨k, hk, hnk⟩ := hall
    have hkv : G.Adj v (f ⟨k, by omega⟩) ∧ G.Adj v (f ⟨k + 1, hk⟩) := by
      have hadj' : (localComplete G v).Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) :=
        (hfadj ⟨k, by omega⟩ ⟨k + 1, hk⟩).mpr (Or.inl rfl)
      exact hadj'.2.resolve_left hnk
    -- Any `f i` with `i ∉ {k, k + 1}` is neither `v` nor adjacent to `v` in `G`.
    have hout : ∀ i : Fin m, i.1 ≠ k → i.1 ≠ k + 1 → f i ≠ v ∧ ¬G.Adj v (f i) := by
      intro i hik hik1
      by_cases hlt : i.1 < k
      · have hne : f i ≠ f ⟨k + 1, hk⟩ := fun h => by
          have := congrArg Fin.val (hfinj h); dsimp at this; omega
        have hnadj : ¬(localComplete G v).Adj (f i) (f ⟨k + 1, hk⟩) := by
          intro h; have := (hfadj i ⟨k + 1, hk⟩).mp h; dsimp at this; omega
        exact ⟨fun hv => hnadj (localComplete_adj_of_closedN hne (Or.inl hv) (Or.inr hkv.2)),
          fun hvi => hnadj (localComplete_adj_of_closedN hne (Or.inr hvi) (Or.inr hkv.2))⟩
      · have hne : f i ≠ f ⟨k, by omega⟩ := fun h => by
          have := congrArg Fin.val (hfinj h); dsimp at this; omega
        have hnadj : ¬(localComplete G v).Adj (f i) (f ⟨k, by omega⟩) := by
          intro h; have := (hfadj i ⟨k, by omega⟩).mp h; dsimp at this; omega
        exact ⟨fun hv => hnadj (localComplete_adj_of_closedN hne (Or.inl hv) (Or.inr hkv.1)),
          fun hvi => hnadj (localComplete_adj_of_closedN hne (Or.inr hvi) (Or.inr hkv.1))⟩
    have hfv : ∀ i : Fin m, f i ≠ v := by
      intro i
      by_cases hik : i.1 = k
      · have : i = ⟨k, by omega⟩ := Fin.ext hik
        rw [this]; exact hkv.1.ne.symm
      · by_cases hik1 : i.1 = k + 1
        · have : i = ⟨k + 1, hk⟩ := Fin.ext hik1
          rw [this]; exact hkv.2.ne.symm
        · exact (hout i hik hik1).1
    have hgv_iff : ∀ i : Fin m, G.Adj v (f i) ↔ i.1 = k ∨ i.1 = k + 1 := by
      intro i
      constructor
      · intro hvi
        by_contra h
        push Not at h
        exact (hout i h.1 h.2).2 hvi
      · rintro (hik | hik1)
        · have : i = ⟨k, by omega⟩ := Fin.ext hik; rw [this]; exact hkv.1
        · have : i = ⟨k + 1, hk⟩ := Fin.ext hik1; rw [this]; exact hkv.2
    -- Every other consecutive edge of `f` already lies in `G`.
    have hother : ∀ (i : ℕ) (hi : i + 1 < m), i ≠ k →
        G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
      intro i hi hne
      have hadj' : (localComplete G v).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) :=
        (hfadj ⟨i, by omega⟩ ⟨i + 1, hi⟩).mpr (Or.inl rfl)
      rcases hadj'.2 with h | ⟨h1, h2⟩
      · exact h
      · have hc1 := (hgv_iff ⟨i, by omega⟩).mp h1
        have hc2 := (hgv_iff ⟨i + 1, hi⟩).mp h2
        dsimp at hc1 hc2
        omega
    -- Insert `v` between `f k` and `f (k + 1)`, then take the length-`m` prefix!
    let g : Fin m → α := fun i =>
      if h1 : i.1 ≤ k then f ⟨i.1, by omega⟩
      else if h2 : i.1 = k + 1 then v
      else f ⟨i.1 - 1, by omega⟩
    have hginj : Function.Injective g := by
      intro i j hij
      dsimp only [g] at hij
      split_ifs at hij with hi1 hi2 hj1 hj2 hj1' hj2'
      · have := congrArg Fin.val (hfinj hij); dsimp at this; exact Fin.ext this
      · exact (hfv _ hij).elim
      · have := congrArg Fin.val (hfinj hij); dsimp at this; omega
      · exact (hfv _ hij.symm).elim
      · exact Fin.ext (by omega)
      · exact (hfv _ hij.symm).elim
      · have := congrArg Fin.val (hfinj hij); dsimp at this; omega
      · exact (hfv _ hij).elim
      · have := congrArg Fin.val (hfinj hij); dsimp at this; exact Fin.ext (by omega)
    have hgadj : ∀ i j : Fin m, G.Adj (g i) (g j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
      -- Prove the `i.1 < j.1` case and conclude by symmetry and looplessness.
      have hlt : ∀ i j : Fin m, i.1 < j.1 → (G.Adj (g i) (g j) ↔ i.1 + 1 = j.1) := by
        intro i j hij
        dsimp only [g]
        split_ifs with hi1 hi2 hj1 hj2 hj1' hj2'
        · constructor
          · intro h
            have h' := (hfadj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).mp (le_localComplete G v h)
            dsimp at h'; omega
          · intro heq
            have hlt_m : i.1 + 1 < m := by omega
            have h1 := hother i.1 hlt_m (by omega)
            have hfi : (⟨i.1, by omega⟩ : Fin m) = i := Fin.ext rfl
            have hfj : (⟨i.1 + 1, hlt_m⟩ : Fin m) = j := Fin.ext heq
            simpa only [Fin.eta] using (hfi ▸ hfj ▸ h1)
        · constructor
          · intro h
            have hc := (hgv_iff ⟨i.1, by omega⟩).mp h.symm
            dsimp at hc; omega
          · intro heq
            exact ((hgv_iff ⟨i.1, by omega⟩).mpr (Or.inl (by dsimp; omega))).symm
        · constructor
          · intro h
            have h' := (hfadj ⟨i.1, by omega⟩ ⟨j.1 - 1, by omega⟩).mp (le_localComplete G v h)
            dsimp at h'
            have : i.1 = k ∧ j.1 - 1 = k + 1 := by omega
            have hfi : (⟨i.1, by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext this.1
            have hfj : (⟨j.1 - 1, by omega⟩ : Fin m) = ⟨k + 1, hk⟩ := Fin.ext this.2
            rw [hfi, hfj] at h
            exact (hnk h).elim
          · intro heq; omega
        · omega
        · omega
        · constructor
          · intro h
            have hc := (hgv_iff ⟨j.1 - 1, by omega⟩).mp h
            dsimp at hc; omega
          · intro heq
            exact (hgv_iff ⟨j.1 - 1, by omega⟩).mpr (Or.inr (by dsimp; omega))
        · omega
        · omega
        · constructor
          · intro h
            have h' := (hfadj ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩).mp (le_localComplete G v h)
            dsimp at h'; omega
          · intro heq
            have hlt_m : (i.1 - 1) + 1 < m := by omega
            have h1 := hother (i.1 - 1) hlt_m (by omega)
            have : (⟨(i.1 - 1) + 1, hlt_m⟩ : Fin m) = ⟨j.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [← this]
      intro i j
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · rw [hlt i j h]; omega
      · have hij : i = j := Fin.ext h
        subst hij
        simp
      · rw [adj_comm, hlt j i h]; omega
    exact hpk g hginj hgadj

/-- If `H` is closed, claw-free, and `P_m`-free, then `rootGraph H` has no simple path on
`m + 1` vertices (hence every `Nodup` chain in `rootGraph H` has length `≤ m`). -/
private lemma cf_rootGraph_no_path {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} {m : ℕ}
    (hclaw : IsClawFree H) (hpk : IsPkFree H m) (hclosed : ∀ v : α, ¬IsEligible H v)
    {P : List (Finset α ⊕ α)} (hnd : P.Nodup) (hch : P.IsChain (rootGraph H).Adj)
    (hlen : m + 1 ≤ P.length) : False := by
  classical
  have hstep : ∀ i : Fin m, (rootGraph H).Adj (P[i.1]'(by omega)) (P[i.1 + 1]'(by omega)) :=
    fun i => List.isChain_iff_getElem.mp hch i.1 (by omega)
  let e : Fin m → α := fun i => (hstep i).2.choose
  have he1 : ∀ i : Fin m, rootInc H (e i) (P[i.1]'(by omega)) :=
    fun i => (hstep i).2.choose_spec.1
  have he2 : ∀ i : Fin m, rootInc H (e i) (P[i.1 + 1]'(by omega)) :=
    fun i => (hstep i).2.choose_spec.2
  have hPne : ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length), a ≠ b → P[a]'ha ≠ P[b]'hb := by
    intro a b ha hb hab heq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq
    exact hab (congrArg Fin.val this)
  have heinj : Function.Injective e := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · have hthird := rootInc_third_eq hclaw hclosed (hstep i).1 (he1 i) (he2 i) (hij ▸ he2 j)
      rcases hthird with h | h
      · exact hPne (j.1 + 1) i.1 (by omega) (by omega) (by omega) h
      · exact hPne (j.1 + 1) (i.1 + 1) (by omega) (by omega) (by omega) h
    · have hthird := rootInc_third_eq hclaw hclosed (hstep j).1 (he1 j) (he2 j) (hij.symm ▸ he2 i)
      rcases hthird with h | h
      · exact hPne (i.1 + 1) j.1 (by omega) (by omega) (by omega) h
      · exact hPne (i.1 + 1) (j.1 + 1) (by omega) (by omega) (by omega) h
  refine hpk e heinj (fun i j => ?_)
  constructor
  · intro hadj
    obtain ⟨w, hwi, hwj⟩ := (adj_iff_exists_rootInc hadj.ne).mp hadj
    have h1 := rootInc_third_eq hclaw hclosed (hstep i).1 (he1 i) (he2 i) hwi
    have h2 := rootInc_third_eq hclaw hclosed (hstep j).1 (he1 j) (he2 j) hwj
    have hne_ij : i.1 ≠ j.1 := fun h => hadj.ne (congrArg e (Fin.ext h))
    rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
    · exact (hPne i.1 j.1 (by omega) (by omega) hne_ij heq).elim
    · right
      by_contra h
      exact hPne i.1 (j.1 + 1) (by omega) (by omega) (fun h' => h h'.symm) heq
    · left
      by_contra h
      exact hPne (i.1 + 1) j.1 (by omega) (by omega) h heq
    · exact (hPne (i.1 + 1) (j.1 + 1) (by omega) (by omega) (by omega) heq).elim
  · rintro (h | h)
    · have hne : e i ≠ e j := fun heq => by
        have := congrArg Fin.val (heinj heq); omega
      have hPj : P[i.1 + 1]'(by omega) = P[j.1]'(by omega) := by congr 1
      exact (adj_iff_exists_rootInc hne).mpr ⟨P[j.1]'(by omega), hPj ▸ he2 i, he1 j⟩
    · have hne : e i ≠ e j := fun heq => by
        have := congrArg Fin.val (heinj heq); omega
      have hPi : P[j.1 + 1]'(by omega) = P[i.1]'(by omega) := by congr 1
      exact (adj_iff_exists_rootInc hne).mpr ⟨P[i.1]'(by omega), he1 i, hPi ▸ he2 j⟩

/-! ### Section 2: Finite Loopless Multigraphs, Forests, Jaeger Collapsibility, Contraction & Nash-Williams–Tutte -/

/-- A finite loopless multigraph with vertex type `V` and edge-label type `E`. -/
private structure MGraph (V E : Type*) where
  end₁ : E → V
  end₂ : E → V
  ne : ∀ e : E, end₁ e ≠ end₂ e

private def MGraph.inc {V E : Type*} (M : MGraph V E) (e : E) (v : V) : Prop :=
  M.end₁ e = v ∨ M.end₂ e = v

private def MGraph.sameEnds {V E : Type*} (M : MGraph V E) (e₁ e₂ : E) : Prop :=
  (M.end₁ e₁ = M.end₁ e₂ ∧ M.end₂ e₁ = M.end₂ e₂) ∨
  (M.end₁ e₁ = M.end₂ e₂ ∧ M.end₂ e₁ = M.end₁ e₂)

private def MGraph.toSimpleGraph {V E : Type*} (M : MGraph V E) (S : Finset E) : SimpleGraph V where
  Adj u v := ∃ e ∈ S, (M.end₁ e = u ∧ M.end₂ e = v) ∨ (M.end₁ e = v ∧ M.end₂ e = u)
  symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨e, _, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact M.ne e (h1.trans h2.symm)⟩

private lemma MGraph.toSimpleGraph_mono {V E : Type*} (M : MGraph V E) {S₁ S₂ : Finset E}
    (h : S₁ ⊆ S₂) : M.toSimpleGraph S₁ ≤ M.toSimpleGraph S₂ :=
  fun _ _ ⟨e, he, hp⟩ => ⟨e, h he, hp⟩

private def MGraph.degIn {V E : Type*} [DecidableEq V] (M : MGraph V E) (S : Finset E) (v : V) : ℕ :=
  (S.filter fun e => M.end₁ e = v ∨ M.end₂ e = v).card

private def MGraph.deg {V E : Type*} [DecidableEq V] [Fintype E] (M : MGraph V E) (v : V) : ℕ :=
  M.degIn Finset.univ v

private def MGraph.cutSize {V E : Type*} [DecidableEq V] [Fintype E] (M : MGraph V E) (A : Finset V) : ℕ :=
  (Finset.univ.filter fun e : E =>
    (M.end₁ e ∈ A ∧ M.end₂ e ∉ A) ∨ (M.end₁ e ∉ A ∧ M.end₂ e ∈ A)).card

private def MGraph.crossCount {V E : Type*} [DecidableEq V] [Fintype E] (M : MGraph V E) (φ : V → V) : ℕ :=
  (Finset.univ.filter fun e : E => φ (M.end₁ e) ≠ φ (M.end₂ e)).card

private def MGraph.Supereulerian {V E : Type*} [DecidableEq V] (M : MGraph V E) : Prop :=
  ∃ S : Finset E, (M.toSimpleGraph S).Connected ∧ ∀ v : V, Even (M.degIn S v)

private def MGraph.induced {V E : Type*} (M : MGraph V E) (K : Finset V) :
    MGraph {v : V // v ∈ K} {e : E // M.end₁ e ∈ K ∧ M.end₂ e ∈ K} where
  end₁ e := ⟨M.end₁ e.1, e.2.1⟩
  end₂ e := ⟨M.end₂ e.1, e.2.2⟩
  ne e h := M.ne e.1 (congrArg Subtype.val h)

private def MGraph.IsCollapsible {V E : Type*} [DecidableEq V] (M : MGraph V E) (K : Finset V) : Prop :=
  ∀ O : Finset {v : V // v ∈ K}, Even O.card →
    ∃ S : Finset {e : E // M.end₁ e ∈ K ∧ M.end₂ e ∈ K},
      ((M.induced K).toSimpleGraph S).Connected ∧
      ∀ v : {v : V // v ∈ K}, Odd ((M.induced K).degIn S v) ↔ v ∈ O

private def MGraph.Is3EdgeConn {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (M : MGraph V E) : Prop :=
  ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → 3 ≤ M.cutSize A

private def MGraph.NoSimplePath {V E : Type*} [Fintype E] (M : MGraph V E) (m : ℕ) : Prop :=
  ∀ L : List V, L.Nodup → L.IsChain (M.toSimpleGraph Finset.univ).Adj → L.length < m

private def MGraph.IsForest {V E : Type*} (M : MGraph V E) (S : Finset E) : Prop :=
  (∀ e₁ ∈ S, ∀ e₂ ∈ S, M.sameEnds e₁ e₂ → e₁ = e₂) ∧ (M.toSimpleGraph S).IsAcyclic

private lemma MGraph.degIn_empty {V E : Type*} [DecidableEq V] (M : MGraph V E) (v : V) :
    M.degIn ∅ v = 0 := by
  simp [MGraph.degIn]

private lemma MGraph.degIn_insert_of_notMem {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {S : Finset E} {e : E} (he : e ∉ S) (v : V) :
    M.degIn (insert e S) v = M.degIn S v + if (M.end₁ e = v ∨ M.end₂ e = v) then 1 else 0 := by
  unfold MGraph.degIn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => he (Finset.mem_filter.mp hm).1)]
  · omega

private lemma MGraph.degIn_singleton {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (e : E) (v : V) :
    M.degIn {e} v = if (M.end₁ e = v ∨ M.end₂ e = v) then 1 else 0 := by
  unfold MGraph.degIn
  rw [Finset.filter_singleton]
  split_ifs <;> simp

private lemma MGraph.degIn_union_of_disjoint {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {S₁ S₂ : Finset E} (hd : Disjoint S₁ S₂) (v : V) :
    M.degIn (S₁ ∪ S₂) v = M.degIn S₁ v + M.degIn S₂ v := by
  unfold MGraph.degIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hd

private lemma MGraph.degIn_sdiff {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {S₁ S₂ : Finset E} (hsub : S₁ ⊆ S₂) (v : V) :
    M.degIn (S₂ \ S₁) v = M.degIn S₂ v - M.degIn S₁ v := by
  have hdisj : Disjoint (S₂ \ S₁) S₁ := Finset.sdiff_disjoint
  have hunion : (S₂ \ S₁) ∪ S₁ = S₂ := Finset.sdiff_union_of_subset hsub
  have := M.degIn_union_of_disjoint hdisj v
  rw [hunion] at this
  omega

private lemma MGraph.sum_degIn {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset E) :
    ∑ v : V, M.degIn S v = 2 * S.card := by
  induction S using Finset.induction_on with
  | empty => simp [MGraph.degIn_empty]
  | @insert e S he ih =>
    rw [Finset.card_insert_of_notMem he]
    have hstep : ∑ v : V, M.degIn (insert e S) v =
        (∑ v : V, M.degIn S v) + ∑ v : V, (if M.end₁ e = v ∨ M.end₂ e = v then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => M.degIn_insert_of_notMem he v
    rw [hstep, ih]
    have h2 : ∑ v : V, (if M.end₁ e = v ∨ M.end₂ e = v then 1 else 0) = 2 := by
      have hfilt : (Finset.univ.filter fun v : V => M.end₁ e = v ∨ M.end₂ e = v) = {M.end₁ e, M.end₂ e} := by
        ext v; simp [eq_comm]
      rw [Finset.sum_boole, Nat.cast_id, hfilt, Finset.card_pair (M.ne e)]
    omega

private lemma cf_even_card_symmDiff {α : Type*} [DecidableEq α] {A B : Finset α}
    (hA : Even A.card) (hB : Even B.card) : Even (symmDiff A B).card := by
  have h1 : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
    have hs : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
    have hd : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
    rw [hs, Finset.card_union_of_disjoint hd]
    have hA' := Finset.card_sdiff_add_card_inter A B
    have hB' := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at hB'
    omega
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨a + b - (A ∩ B).card, ?_⟩
  omega

private lemma MGraph.even_card_odd_degIn {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset E) :
    Even (Finset.univ.filter fun v : V => Odd (M.degIn S v)).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hempty : (Finset.univ.filter fun v : V => Odd (M.degIn ∅ v)) = ∅ := by
      ext v; simp [MGraph.degIn_empty]
    rw [hempty]; exact ⟨0, rfl⟩
  | @insert e S he ih =>
    have hset : (Finset.univ.filter fun v : V => Odd (M.degIn (insert e S) v)) =
        symmDiff (Finset.univ.filter fun v : V => Odd (M.degIn S v)) {M.end₁ e, M.end₂ e} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff,
        Finset.mem_insert, Finset.mem_singleton]
      rw [M.degIn_insert_of_notMem he v]
      by_cases hv : M.end₁ e = v ∨ M.end₂ e = v
      · simp only [hv, ↓reduceIte, Nat.odd_add_one]
        have hv' : v = M.end₁ e ∨ v = M.end₂ e := hv.imp Eq.symm Eq.symm
        simp only [hv', not_true_eq_false, and_false, false_or, true_and]
      · simp only [hv, ↓reduceIte, Nat.add_zero]
        have hv' : ¬(v = M.end₁ e ∨ v = M.end₂ e) := fun h => hv (h.imp Eq.symm Eq.symm)
        simp only [hv', not_false_eq_true, and_true, false_and, or_false]
    rw [hset]
    exact cf_even_card_symmDiff ih ⟨1, by rw [Finset.card_pair (M.ne e)]⟩

/-! #### Walk-Edge Splitting, Forest Characterization & Component Counting -/

/-- If a trail `w` (`w.edges.Nodup`) contains edge `s(x, y)`, removing that edge splits `w` into
two walks avoiding `s(x, y)`. -/
private lemma cf_walk_split_at_edge {V : Type*} {G : SimpleGraph V} {x y : V} :
    ∀ {a b : V} (w : G.Walk a b), w.edges.Nodup → s(x, y) ∈ w.edges →
      let G' : SimpleGraph V :=
        { Adj := fun u v => G.Adj u v ∧ s(u, v) ≠ s(x, y)
          symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
          loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
      (G'.Reachable a x ∧ G'.Reachable y b) ∨ (G'.Reachable a y ∧ G'.Reachable x b)
  | _, _, .nil, _, hm => by simp at hm
  | a, b, .cons (v := c) h r, hnd, hm => by
    intro G'
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at hm
    have hwalk_no : ∀ {p q : V} (u : G.Walk p q), s(x, y) ∉ u.edges → G'.Reachable p q := by
      intro p q u hu
      induction u with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hstep rest ih =>
        rw [Walk.edges_cons, List.mem_cons, not_or] at hu
        exact (SimpleGraph.Adj.reachable (G := G') ⟨hstep, Ne.symm hu.1⟩).trans (ih hu.2)
    rcases hm with heq | hmem
    · have hreach_r : G'.Reachable c b := hwalk_no r (heq ▸ hnd.1)
      rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hreach_r⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hreach_r⟩
    · have hadj' : G'.Adj a c := ⟨h, fun heq => hnd.1 (heq ▸ hmem)⟩
      rcases cf_walk_split_at_edge r hnd.2 hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hadj'.reachable.trans h1, h2⟩
      · exact Or.inr ⟨hadj'.reachable.trans h1, h2⟩

private lemma MGraph.reachable_insert_iff {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset E) (e : E) (u v : V) :
    (M.toSimpleGraph (insert e S)).Reachable u v ↔
      (M.toSimpleGraph S).Reachable u v ∨
      ((M.toSimpleGraph S).Reachable u (M.end₁ e) ∧ (M.toSimpleGraph S).Reachable (M.end₂ e) v) ∨
      ((M.toSimpleGraph S).Reachable u (M.end₂ e) ∧ (M.toSimpleGraph S).Reachable (M.end₁ e) v) := by
  constructor
  · rintro ⟨w⟩
    let p := w.toPath
    have hnd : p.1.edges.Nodup := p.2.isTrail.edges_nodup
    have hlift_no : ∀ {a b : V} (q : (M.toSimpleGraph (insert e S)).Walk a b),
        s(M.end₁ e, M.end₂ e) ∉ q.edges → (M.toSimpleGraph S).Reachable a b := by
      intro a b q hq
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hstep rest ih =>
        rw [Walk.edges_cons, List.mem_cons, not_or] at hq
        obtain ⟨e', he', hend⟩ := hstep
        have he'S : e' ∈ S := by
          rcases Finset.mem_insert.mp he' with rfl | hS
          · exfalso
            apply hq.1
            rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
          · exact hS
        exact (SimpleGraph.Adj.reachable (G := M.toSimpleGraph S) ⟨e', he'S, hend⟩).trans (ih hq.2)
    by_cases hmem : s(M.end₁ e, M.end₂ e) ∈ p.1.edges
    · right
      have hG'_le : ∀ {a b : V},
          ((M.toSimpleGraph (insert e S)).Adj a b ∧ s(a, b) ≠ s(M.end₁ e, M.end₂ e)) →
          (M.toSimpleGraph S).Adj a b := by
        rintro a b ⟨⟨e', he', hend⟩, hne⟩
        rcases Finset.mem_insert.mp he' with rfl | hS
        · exfalso; apply hne
          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        · exact ⟨e', hS, hend⟩
      have hmono : ∀ {a b : V},
          ({ Adj := fun p q => (M.toSimpleGraph (insert e S)).Adj p q ∧ s(p, q) ≠ s(M.end₁ e, M.end₂ e)
             symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
             loopless := ⟨fun _ h => (M.toSimpleGraph (insert e S)).loopless.irrefl _ h.1⟩ } : SimpleGraph V).Reachable a b →
          (M.toSimpleGraph S).Reachable a b := fun hr => hr.mono (fun _ _ h => hG'_le h)
      rcases cf_walk_split_at_edge p.1 hnd hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hmono h1, hmono h2⟩
      · exact Or.inr ⟨hmono h1, hmono h2⟩
    · exact Or.inl (hlift_no p.1 hmem)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono (M.toSimpleGraph_mono (Finset.subset_insert e S))
    · have he_adj : (M.toSimpleGraph (insert e S)).Adj (M.end₁ e) (M.end₂ e) :=
        ⟨e, Finset.mem_insert_self e S, Or.inl ⟨rfl, rfl⟩⟩
      exact ((h1.mono (M.toSimpleGraph_mono (Finset.subset_insert e S))).trans he_adj.reachable).trans
        (h2.mono (M.toSimpleGraph_mono (Finset.subset_insert e S)))
    · have he_adj : (M.toSimpleGraph (insert e S)).Adj (M.end₂ e) (M.end₁ e) :=
        ⟨e, Finset.mem_insert_self e S, Or.inr ⟨rfl, rfl⟩⟩
      exact ((h1.mono (M.toSimpleGraph_mono (Finset.subset_insert e S))).trans he_adj.reachable).trans
        (h2.mono (M.toSimpleGraph_mono (Finset.subset_insert e S)))

private lemma MGraph.isForest_empty {V E : Type*} (M : MGraph V E) : M.IsForest ∅ := by
  refine ⟨by simp, fun v c hc => ?_⟩
  cases c with
  | nil => exact hc.not_nil Walk.Nil.nil
  | cons h _ => obtain ⟨_, he, _⟩ := h; simp at he

private lemma MGraph.isForest_mono {V E : Type*} (M : MGraph V E) {S₁ S₂ : Finset E}
    (hsub : S₁ ⊆ S₂) (hF : M.IsForest S₂) : M.IsForest S₁ := by
  refine ⟨fun e₁ h1 e₂ h2 hse => hF.1 e₁ (hsub h1) e₂ (hsub h2) hse, fun v c hc => ?_⟩
  have hle := M.toSimpleGraph_mono hsub
  have hc' : (c.map (Hom.ofLE hle)).IsCycle :=
    (Walk.isCycle_map_iff_of_injective (f := Hom.ofLE hle) Function.injective_id).mpr hc
  exact hF.2 _ hc'

private lemma MGraph.isForest_insert_iff {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {S : Finset E} {e : E} (hF : M.IsForest S) (he : e ∉ S) :
    M.IsForest (insert e S) ↔ ¬(M.toSimpleGraph S).Reachable (M.end₁ e) (M.end₂ e) := by
  constructor
  · intro hF' hreach
    obtain ⟨w⟩ := hreach
    let p := w.toPath
    have hle := M.toSimpleGraph_mono (Finset.subset_insert e S)
    have hcases : ∀ {a b : V} (q : (M.toSimpleGraph S).Walk a b), a ≠ b →
        (M.toSimpleGraph S).Adj a b ∨ 2 ≤ q.length := by
      intro a b q hab
      cases q with
      | nil => exact (hab rfl).elim
      | cons h1 rest =>
        cases rest with
        | nil => exact Or.inl h1
        | cons _ _ => exact Or.inr (by simp)
    rcases hcases p.1 (M.ne e) with hadj | hlen2
    · obtain ⟨e', he'S, hend⟩ := hadj
      have hse : M.sameEnds e e' := by
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
      have heq := hF'.1 e (Finset.mem_insert_self e S) e' (Finset.mem_insert_of_mem he'S) hse
      exact he (heq ▸ he'S)
    · let p' := p.1.map (Hom.ofLE hle)
      have hp'_path : p'.IsPath :=
        (Walk.isPath_map_iff_of_injective (f := Hom.ofLE hle) Function.injective_id).mpr p.2
      have he_adj : (M.toSimpleGraph (insert e S)).Adj (M.end₂ e) (M.end₁ e) :=
        ⟨e, Finset.mem_insert_self e S, Or.inr ⟨rfl, rfl⟩⟩
      let cyc := Walk.cons he_adj p'
      have hlen : 3 ≤ cyc.length := by
        have : p'.length = p.1.length := Walk.length_map _ _
        simp [cyc, this]; omega
      have hcyc : cyc.IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length]
        exact ⟨by simpa [cyc] using hp'_path, hlen⟩
      exact hF'.2 cyc hcyc
  · intro hnr
    refine ⟨?_, ?_⟩
    · intro e₁ h1 e₂ h2 hse
      rcases Finset.mem_insert.mp h1 with rfl | h1S <;> rcases Finset.mem_insert.mp h2 with rfl | h2S
      · rfl
      · exfalso
        have hadj : (M.toSimpleGraph S).Adj (M.end₁ e₁) (M.end₂ e₁) := by
          rcases hse with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact ⟨e₂, h2S, Or.inl ⟨h1'.symm, h2'.symm⟩⟩
          · exact ⟨e₂, h2S, Or.inr ⟨h2'.symm, h1'.symm⟩⟩
        exact hnr hadj.reachable
      · exfalso
        have hadj : (M.toSimpleGraph S).Adj (M.end₁ e₂) (M.end₂ e₂) := by
          rcases hse with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact ⟨e₁, h1S, Or.inl ⟨h1', h2'⟩⟩
          · exact ⟨e₁, h1S, Or.inr ⟨h1', h2'⟩⟩
        exact hnr hadj.reachable
      · exact hF.1 e₁ h1S e₂ h2S hse
    · intro v c hc
      have hG'_le : ∀ {a b : V},
          ((M.toSimpleGraph (insert e S)).Adj a b ∧ s(a, b) ≠ s(M.end₁ e, M.end₂ e)) →
          (M.toSimpleGraph S).Adj a b := by
        rintro a b ⟨⟨e', he', hend⟩, hne⟩
        rcases Finset.mem_insert.mp he' with rfl | hS
        · exfalso; apply hne
          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        · exact ⟨e', hS, hend⟩
      by_cases hmem : s(M.end₁ e, M.end₂ e) ∈ c.edges
      · have hmono : ∀ {a b : V},
            ({ Adj := fun p q => (M.toSimpleGraph (insert e S)).Adj p q ∧ s(p, q) ≠ s(M.end₁ e, M.end₂ e)
               symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
               loopless := ⟨fun _ h => (M.toSimpleGraph (insert e S)).loopless.irrefl _ h.1⟩ } : SimpleGraph V).Reachable a b →
            (M.toSimpleGraph S).Reachable a b := fun hr => hr.mono (fun _ _ h => hG'_le h)
        rcases cf_walk_split_at_edge c hc.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnr ((hmono h1).symm.trans (hmono h2).symm)
        · exact hnr ((hmono h2).trans (hmono h1))
      · -- Every edge of `c` already lies in `S`, contradicting `hF.2`.
        have hlift : ∀ {a b : V} (q : (M.toSimpleGraph (insert e S)).Walk a b),
            s(M.end₁ e, M.end₂ e) ∉ q.edges →
            ∃ q' : (M.toSimpleGraph S).Walk a b, q'.map (Hom.ofLE (M.toSimpleGraph_mono (Finset.subset_insert e S))) = q := by
          intro a b q hq
          induction q with
          | nil => exact ⟨.nil, rfl⟩
          | cons hstep rest ih =>
            rw [Walk.edges_cons, List.mem_cons, not_or] at hq
            obtain ⟨r', hr'⟩ := ih hq.2
            exact ⟨Walk.cons (hG'_le ⟨hstep, Ne.symm hq.1⟩) r', by simp [hr']⟩
        obtain ⟨c', hc'eq⟩ := hlift c hmem
        have hc'cyc : c'.IsCycle :=
          (Walk.isCycle_map_iff_of_injective
            (f := Hom.ofLE (M.toSimpleGraph_mono (Finset.subset_insert e S)))
            Function.injective_id).mp (hc'eq ▸ hc)
        exact hF.2 c' hc'cyc

/-- Connected component of `v` in `G` as a `Finset V`. -/
private noncomputable def cf_comp {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  open scoped Classical in
  Finset.univ.filter (G.Reachable v)

private noncomputable def cf_numComp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.image (cf_comp G)).card

private lemma cf_comp_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    cf_comp G u = cf_comp G v ↔ G.Reachable u v := by
  classical
  constructor
  · intro h
    have hv : v ∈ cf_comp G v := by simp [cf_comp]
    rw [← h] at hv
    exact (Finset.mem_filter.mp hv).2
  · intro hr
    ext w
    simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩

private lemma cf_connected_iff_numComp_eq_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : G.Connected ↔ cf_numComp G = 1 := by
  classical
  constructor
  · intro hconn
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have himg : Finset.univ.image (cf_comp G) = {cf_comp G v₀} := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨u, rfl⟩
        exact (cf_comp_eq_iff G u v₀).mpr (hconn u v₀)
      · rintro rfl; exact ⟨v₀, rfl⟩
    simp [cf_numComp, himg]
  · intro h1
    obtain ⟨C, hC⟩ := Finset.card_eq_one.mp h1
    refine ⟨fun u v => ?_⟩
    have hu : cf_comp G u = C := Finset.mem_singleton.mp (hC ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u))
    have hv : cf_comp G v = C := Finset.mem_singleton.mp (hC ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v))
    exact (cf_comp_eq_iff G u v).mp (hu.trans hv.symm)

private lemma MGraph.numComp_insert_of_not_reachable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset E) (e : E)
    (hnr : ¬(M.toSimpleGraph S).Reachable (M.end₁ e) (M.end₂ e)) :
    cf_numComp (M.toSimpleGraph (insert e S)) + 1 = cf_numComp (M.toSimpleGraph S) := by
  classical
  set G := M.toSimpleGraph S
  set G' := M.toSimpleGraph (insert e S)
  set C₁ := cf_comp G (M.end₁ e)
  set C₂ := cf_comp G (M.end₂ e)
  have hC12 : C₁ ≠ C₂ := fun h => hnr ((cf_comp_eq_iff G _ _).mp h)
  have hcomp' : ∀ v : V, cf_comp G' v =
      if G.Reachable v (M.end₁ e) ∨ G.Reachable v (M.end₂ e) then C₁ ∪ C₂ else cf_comp G v := by
    intro v
    ext w
    simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [M.reachable_insert_iff S e v w]
    split_ifs with hv
    · simp only [Finset.mem_union, C₁, C₂, cf_comp, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with hv1 | hv2
      · constructor
        · rintro (h | ⟨_, h2⟩ | ⟨_, h1⟩)
          · exact Or.inl (hv1.symm.trans h)
          · exact Or.inr h2
          · exact Or.inl h1
        · rintro (h | h)
          · exact Or.inl (hv1.trans h)
          · exact Or.inr (Or.inl ⟨hv1, h⟩)
      · constructor
        · rintro (h | ⟨_, h2⟩ | ⟨_, h1⟩)
          · exact Or.inr (hv2.symm.trans h)
          · exact Or.inr h2
          · exact Or.inl h1
        · rintro (h | h)
          · exact Or.inr (Or.inr ⟨hv2, h⟩)
          · exact Or.inl (hv2.trans h)
    · push Not at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.resolve_right (by rintro (⟨h1, _⟩ | ⟨h2, _⟩) <;> [exact hv.1 h1; exact hv.2 h2]), Or.inl⟩
  have hnot_union : C₁ ∪ C₂ ∉ Finset.univ.image (cf_comp G) := by
    intro hmem
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
    have h1 : G.Reachable v (M.end₁ e) := by
      have : M.end₁ e ∈ C₁ ∪ C₂ := Finset.mem_union_left _ (by simp [C₁, cf_comp])
      rw [← hv] at this; exact (Finset.mem_filter.mp this).2
    have h2 : G.Reachable v (M.end₂ e) := by
      have : M.end₂ e ∈ C₁ ∪ C₂ := Finset.mem_union_right _ (by simp [C₂, cf_comp])
      rw [← hv] at this; exact (Finset.mem_filter.mp this).2
    exact hnr (h1.symm.trans h2)
  have himg : Finset.univ.image (cf_comp G') =
      insert (C₁ ∪ C₂) ((Finset.univ.image (cf_comp G)).erase C₁ |>.erase C₂) := by
    ext C
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨v, rfl⟩
      rw [hcomp' v]
      split_ifs with hv
      · exact Or.inl rfl
      · push Not at hv
        right
        refine ⟨fun h => hv.2 ((cf_comp_eq_iff G v _).mp h),
          fun h => hv.1 ((cf_comp_eq_iff G v _).mp h), v, rfl⟩
    · rintro (rfl | ⟨hne2, hne1, v, rfl⟩)
      · refine ⟨M.end₁ e, ?_⟩
        rw [hcomp' (M.end₁ e)]
        simp
      · refine ⟨v, ?_⟩
        rw [hcomp' v]
        have h1 : ¬G.Reachable v (M.end₁ e) := fun h => hne1 ((cf_comp_eq_iff G v _).mpr h)
        have h2 : ¬G.Reachable v (M.end₂ e) := fun h => hne2 ((cf_comp_eq_iff G v _).mpr h)
        simp [h1, h2]
  have hC1_mem : C₁ ∈ Finset.univ.image (cf_comp G) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hC2_mem : C₂ ∈ (Finset.univ.image (cf_comp G)).erase C₁ :=
    Finset.mem_erase.mpr ⟨hC12.symm, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hnot_er : C₁ ∪ C₂ ∉ ((Finset.univ.image (cf_comp G)).erase C₁).erase C₂ :=
    fun h => hnot_union (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
  unfold cf_numComp
  rw [himg, Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hC2_mem,
    Finset.card_erase_of_mem hC1_mem]
  have hge2 : 2 ≤ (Finset.univ.image (cf_comp G)).card := by
    have hsub : ({C₁, C₂} : Finset (Finset V)) ⊆ Finset.univ.image (cf_comp G) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hC1_mem
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hC12] at this
  omega

private lemma MGraph.forest_card_add_numComp {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {S : Finset E} (hF : M.IsForest S) :
    S.card + cf_numComp (M.toSimpleGraph S) = Fintype.card V := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hcomp0 : ∀ v : V, cf_comp (M.toSimpleGraph ∅) v = {v} := by
      intro v; ext w
      simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨p⟩; cases p with
        | nil => rfl
        | cons h _ => obtain ⟨_, he, _⟩ := h; simp at he
      · rintro rfl; exact SimpleGraph.Reachable.refl _
    have hinj : Function.Injective (cf_comp (M.toSimpleGraph ∅)) := fun u v h => by
      rw [hcomp0 u, hcomp0 v] at h
      exact Finset.singleton_injective h
    simp [cf_numComp, Finset.card_image_of_injective _ hinj]
  | @insert e S he ih =>
    have hFS : M.IsForest S := M.isForest_mono (Finset.subset_insert e S) hF
    have hnr : ¬(M.toSimpleGraph S).Reachable (M.end₁ e) (M.end₂ e) :=
      (M.isForest_insert_iff hFS he).mp hF
    have hstep := M.numComp_insert_of_not_reachable S e hnr
    have hih := ih hFS
    rw [Finset.card_insert_of_notMem he]
    omega

private lemma MGraph.forest_card_le {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [DecidableEq E]
    (M : MGraph V E) {S : Finset E} (hF : M.IsForest S) :
    S.card ≤ Fintype.card V - 1 := by
  classical
  have h1 := M.forest_card_add_numComp hF
  have hpos : 1 ≤ cf_numComp (M.toSimpleGraph S) := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    exact Finset.card_pos.mpr ⟨cf_comp (M.toSimpleGraph S) v₀, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩
  omega

private lemma MGraph.forest_connected_iff_card {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [DecidableEq E]
    (M : MGraph V E) {S : Finset E} (hF : M.IsForest S) :
    (M.toSimpleGraph S).Connected ↔ S.card + 1 = Fintype.card V := by
  rw [cf_connected_iff_numComp_eq_one]
  have := M.forest_card_add_numComp hF
  omega

/-- **Single-Edge Swap Connectivity Preservation**: replacing `b ∈ H` by `a ∉ H` in a forest `H`
when `a` connects `end₁ a, end₂ a` in `H` but not in `H.erase b` preserves exact connected components. -/
private lemma MGraph.reachable_swap_iff {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {H : Finset E} (hF : M.IsForest H) {b a : E}
    (hb : b ∈ H) (ha : a ∉ H)
    (hreach : (M.toSimpleGraph H).Reachable (M.end₁ a) (M.end₂ a))
    (hnr : ¬(M.toSimpleGraph (H.erase b)).Reachable (M.end₁ a) (M.end₂ a))
    (u v : V) :
    (M.toSimpleGraph (insert a (H.erase b))).Reachable u v ↔ (M.toSimpleGraph H).Reachable u v := by
  set H' := H.erase b
  have hH_eq : insert b H' = H := Finset.insert_erase hb
  have hreach' : (M.toSimpleGraph (insert b H')).Reachable (M.end₁ a) (M.end₂ a) := hH_eq ▸ hreach
  rw [M.reachable_insert_iff H' b] at hreach'
  have hcross : ((M.toSimpleGraph H').Reachable (M.end₁ a) (M.end₁ b) ∧
      (M.toSimpleGraph H').Reachable (M.end₂ b) (M.end₂ a)) ∨
      ((M.toSimpleGraph H').Reachable (M.end₁ a) (M.end₂ b) ∧
      (M.toSimpleGraph H').Reachable (M.end₁ b) (M.end₂ a)) :=
    hreach'.resolve_left hnr
  have ha_adj : (M.toSimpleGraph (insert a H')).Adj (M.end₁ a) (M.end₂ a) :=
    ⟨a, Finset.mem_insert_self a H', Or.inl ⟨rfl, rfl⟩⟩
  have hsub : M.toSimpleGraph H' ≤ M.toSimpleGraph (insert a H') :=
    M.toSimpleGraph_mono (Finset.subset_insert a H')
  have hb_reach : (M.toSimpleGraph (insert a H')).Reachable (M.end₁ b) (M.end₂ b) := by
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (((h1.mono hsub).symm.trans ha_adj.reachable).trans (h2.mono hsub).symm)
    · exact ((h2.mono hsub).trans (ha_adj.reachable.symm)).trans (h1.mono hsub)
  have _ := ha; have _ := hF
  constructor
  · intro hr
    rw [M.reachable_insert_iff H' a] at hr
    have hle : M.toSimpleGraph H' ≤ M.toSimpleGraph H := M.toSimpleGraph_mono (Finset.erase_subset b H)
    rcases hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.mono hle
    · exact ((h1.mono hle).trans hreach).trans (h2.mono hle)
    · exact ((h1.mono hle).trans hreach.symm).trans (h2.mono hle)
  · intro hr
    rw [← hH_eq, M.reachable_insert_iff H' b] at hr
    rcases hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.mono hsub
    · exact ((h1.mono hsub).trans hb_reach).trans (h2.mono hsub)
    · exact ((h1.mono hsub).trans hb_reach.symm).trans (h2.mono hsub)

/-! #### Jaeger Parity Lemma, Triangle Collapsibility, and Contraction Reflection -/

/-- Leaf existence in any nonempty forest: there exists a vertex of degree `1` in `T`. -/
private lemma MGraph.exists_leaf_of_forest {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {T : Finset E} (hF : M.IsForest T) (hne : T.Nonempty) :
    ∃ v : V, M.degIn T v = 1 := by
  classical
  set A : Finset V := Finset.univ.filter fun v : V => 1 ≤ M.degIn T v
  obtain ⟨e₀, he₀⟩ := hne
  have he1A : M.end₁ e₀ ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, Or.inl rfl⟩⟩
  have hsing : ∀ v ∉ A, cf_comp (M.toSimpleGraph T) v = {v} := by
    intro v hv
    have hd0 : M.degIn T v = 0 := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv; omega
    ext w
    simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨p⟩; cases p with
      | nil => rfl
      | cons hadj _ =>
        obtain ⟨e, heT, hend⟩ := hadj
        have hpos : 1 ≤ M.degIn T v := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heT, by
          rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]⟩⟩
        omega
    · rintro rfl; exact SimpleGraph.Reachable.refl _
  -- Distinct vertices outside `A` give distinct singleton components, plus `cf_comp T (end₁ e₀)` is not a singleton of `v ∉ A`.
  have hC0_not : cf_comp (M.toSimpleGraph T) (M.end₁ e₀) ∉ (Finset.univ \ A).image (cf_comp (M.toSimpleGraph T)) := by
    intro hmem
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    have hv_eq : M.end₁ e₀ = v := by
      have : M.end₁ e₀ ∈ cf_comp (M.toSimpleGraph T) (M.end₁ e₀) := by simp [cf_comp]
      rw [← heq, hsing v hvA, Finset.mem_singleton] at this; exact this
    exact hvA (hv_eq ▸ he1A)
  have hsub : insert (cf_comp (M.toSimpleGraph T) (M.end₁ e₀))
      ((Finset.univ \ A).image (cf_comp (M.toSimpleGraph T))) ⊆
      Finset.univ.image (cf_comp (M.toSimpleGraph T)) := by
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC'
      exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hinj_out : Set.InjOn (cf_comp (M.toSimpleGraph T)) (Finset.univ \ A : Finset V) := by
    intro u hu v hv heq
    rw [hsing u (Finset.mem_sdiff.mp hu).2, hsing v (Finset.mem_sdiff.mp hv).2] at heq
    exact Finset.singleton_injective heq
  have hnum_ge : (Fintype.card V - A.card) + 1 ≤ cf_numComp (M.toSimpleGraph T) := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hC0_not, Finset.card_image_of_injOn hinj_out,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ] at hcard
    simpa [cf_numComp, Nat.add_comm] using hcard
  have hT_le : T.card + 1 ≤ A.card := by
    have := M.forest_card_add_numComp hF
    have hAle : A.card ≤ Fintype.card V := Finset.card_le_univ A
    omega
  have hsumA : ∑ v ∈ A, M.degIn T v = 2 * T.card := by
    rw [← M.sum_degIn T]
    refine Finset.sum_subset (Finset.subset_univ A) fun v _ hvA => ?_
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvA
    omega
  by_contra hno
  push Not at hno
  have hge2 : ∀ v ∈ A, 2 ≤ M.degIn T v := by
    intro v hv
    have h1 : 1 ≤ M.degIn T v := (Finset.mem_filter.mp hv).2
    have hne1 := hno v
    omega
  have hsum_ge : 2 * A.card ≤ ∑ v ∈ A, M.degIn T v := by
    calc 2 * A.card = ∑ _ ∈ A, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ A, M.degIn T v := Finset.sum_le_sum hge2
  omega

/-- **Forest Parity Lemma (Jaeger leaf-peeling)**: in any forest `T`, every parity demand `O`
having even intersection with each connected component of `T` is realized by a subforest `S ⊆ T`. -/
private lemma cf_forest_parity {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) :
    ∀ (k : ℕ) (T : Finset E), T.card = k → M.IsForest T →
      ∀ O : Finset V, (∀ v : V, Even (O ∩ cf_comp (M.toSimpleGraph T) v).card) →
        ∃ S ⊆ T, ∀ v : V, Odd (M.degIn S v) ↔ v ∈ O := by
  intro k
  induction k with
  | zero =>
    intro T hcard _ O hO
    have hTe : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hTe
    refine ⟨∅, Finset.Subset.rfl, fun v => ?_⟩
    simp only [MGraph.degIn_empty, Nat.not_odd_zero, false_iff]
    intro hvO
    have hcomp : cf_comp (M.toSimpleGraph ∅) v = {v} := by
      ext w
      simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨p⟩; cases p with
        | nil => rfl
        | cons h _ => obtain ⟨_, he, _⟩ := h; simp at he
      · rintro rfl; exact SimpleGraph.Reachable.refl _
    have hev := hO v
    rw [hcomp] at hev
    have hinter : O ∩ {v} = {v} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hvO, h⟩⟩
    rw [hinter, Finset.card_singleton] at hev
    exact Nat.not_even_one hev
  | succ k ih =>
    intro T hcard hF O hO
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv1⟩ := M.exists_leaf_of_forest hF hTne
    obtain ⟨e, he_filt⟩ := Finset.card_eq_one.mp hv1
    have he_mem : e ∈ T.filter fun e' => M.end₁ e' = v ∨ M.end₂ e' = v := by
      rw [he_filt]; exact Finset.mem_singleton_self e
    have heT : e ∈ T := (Finset.mem_filter.mp he_mem).1
    have he_inc : M.end₁ e = v ∨ M.end₂ e = v := (Finset.mem_filter.mp he_mem).2
    let u : V := if M.end₁ e = v then M.end₂ e else M.end₁ e
    have huv : u ≠ v := by
      dsimp only [u]; split_ifs with h
      · exact fun h' => M.ne e (h.trans h'.symm)
      · exact fun h' => h h'
    have hpair_e : ({M.end₁ e, M.end₂ e} : Finset V) = {v, u} := by
      dsimp only [u]; rcases he_inc with h1 | h2
      · simp [h1]
      · have h1ne : M.end₁ e ≠ v := fun h => M.ne e (h.trans h2.symm)
        simp only [h1ne, ↓reduceIte, h2]
        exact Finset.pair_comm _ _
    set T' := T.erase e
    have hT'card : T'.card = k := by rw [Finset.card_erase_of_mem heT]; omega
    have hT'F : M.IsForest T' := M.isForest_mono (Finset.erase_subset e T) hF
    have hTeq : insert e T' = T := Finset.insert_erase heT
    -- In `T'`, `v` has degree `0`, so `cf_comp T' v = {v}`, while `cf_comp T' u = cf_comp T v \ {v}`.
    have hv_deg' : M.degIn T' v = 0 := by
      have h1 : M.degIn (insert e T') v = M.degIn T' v + if M.end₁ e = v ∨ M.end₂ e = v then 1 else 0 :=
        M.degIn_insert_of_notMem (Finset.notMem_erase e T) v
      rw [hTeq, hv1] at h1
      split_ifs at h1
      omega
    have hcomp_v' : cf_comp (M.toSimpleGraph T') v = {v} := by
      ext w
      simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨p⟩; cases p with
        | nil => rfl
        | cons hadj _ =>
          obtain ⟨e', he'T', hend⟩ := hadj
          have hpos : 1 ≤ M.degIn T' v := Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he'T', by
            rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]⟩⟩
          omega
      · rintro rfl; exact SimpleGraph.Reachable.refl _
    have hcomp_other : ∀ w : V, w ≠ v →
        cf_comp (M.toSimpleGraph T') w = (cf_comp (M.toSimpleGraph T) w).erase v := by
      intro w hwv
      ext z
      simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      rw [← hTeq, M.reachable_insert_iff T' e w z]
      have hnv : ∀ a : V, (M.toSimpleGraph T').Reachable a v → a = v := fun a hr => by
        have : a ∈ cf_comp (M.toSimpleGraph T') v := by
          simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and]; exact hr.symm
        rw [hcomp_v', Finset.mem_singleton] at this; exact this
      have hnv_w : ¬(M.toSimpleGraph T').Reachable w v := fun hr => hwv (hnv w hr)
      have hnv_z : ∀ hzv : z ≠ v, ¬(M.toSimpleGraph T').Reachable v z :=
        fun hzv hr => hzv (hnv z hr.symm)
      constructor
      · intro hr
        refine ⟨fun h => hwv (hnv w (h ▸ hr)), Or.inl hr⟩
      · rintro ⟨hzv, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact h
        · rcases he_inc with h1e | h2e
          · exact (hnv_w (h1e ▸ h1)).elim
          · exact (hnv_z hzv (h2e ▸ h2)).elim
        · rcases he_inc with h1e | h2e
          · exact (hnv_z hzv (h1e ▸ h2)).elim
          · exact (hnv_w (h2e ▸ h1)).elim
    have huv_reach_T : (M.toSimpleGraph T).Reachable u v := by
      have hadj : (M.toSimpleGraph T).Adj (M.end₁ e) (M.end₂ e) := ⟨e, heT, Or.inl ⟨rfl, rfl⟩⟩
      dsimp only [u]; rcases he_inc with h1 | h2
      · simp only [h1, ↓reduceIte]; rw [← h1]; exact hadj.symm.reachable
      · have h1ne : M.end₁ e ≠ v := fun h => M.ne e (h.trans h2.symm)
        simp only [h1ne, ↓reduceIte]; rw [← h2]; exact hadj.reachable
    by_cases hvO : v ∈ O
    · -- Flip `v` and `u` in `O`!
      set O' : Finset V := symmDiff O {v, u}
      have hO' : ∀ w : V, Even (O' ∩ cf_comp (M.toSimpleGraph T') w).card := by
        intro w
        by_cases hwv : w = v
        · subst w
          rw [hcomp_v']
          have hv_not : v ∉ O' := by simp [O', Finset.mem_symmDiff, hvO]
          have hempty : O' ∩ {v} = ∅ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨hz1, rfl⟩; exact hv_not hz1
          rw [hempty]; exact ⟨0, rfl⟩
        · rw [hcomp_other w hwv]
          by_cases hwu : (M.toSimpleGraph T).Reachable w u
          · have hcomp_eq : cf_comp (M.toSimpleGraph T) w = cf_comp (M.toSimpleGraph T) v :=
              (cf_comp_eq_iff _ w v).mpr (hwu.trans huv_reach_T)
            have hv_in : v ∈ cf_comp (M.toSimpleGraph T) w := by
              rw [hcomp_eq]; simp [cf_comp]
            have hu_in : u ∈ cf_comp (M.toSimpleGraph T) w := by
              simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and]; exact hwu
            have hsd : O' ∩ (cf_comp (M.toSimpleGraph T) w).erase v =
                symmDiff (O ∩ cf_comp (M.toSimpleGraph T) w) {v, u} := by
              ext z
              simp only [O', Finset.mem_inter, Finset.mem_erase, Finset.mem_symmDiff,
                Finset.mem_insert, Finset.mem_singleton]
              by_cases hzv : z = v
              · subst hzv; simp [hvO, hv_in]
              · by_cases hzu : z = u
                · subst hzu; simp [hzv, hu_in]
                · simp [hzv, hzu]
            rw [hsd]
            exact cf_even_card_symmDiff (hO w) ⟨1, by rw [Finset.card_pair huv.symm]⟩
          · have hv_not : v ∉ cf_comp (M.toSimpleGraph T) w := by
              simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and]
              intro h; exact hwu (h.trans huv_reach_T.symm)
            have hu_not : u ∉ cf_comp (M.toSimpleGraph T) w := by
              simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and]; exact hwu
            have heq : O' ∩ (cf_comp (M.toSimpleGraph T) w).erase v = O ∩ cf_comp (M.toSimpleGraph T) w := by
              ext z
              simp only [O', Finset.mem_inter, Finset.mem_erase, Finset.mem_symmDiff,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hz1, hzv, hzw⟩
                have hzu : z ≠ u := fun h => hu_not (h ▸ hzw)
                simp only [hzv, hzu, or_self, not_false_eq_true, and_true, false_and, or_false] at hz1
                exact ⟨hz1, hzw⟩
              · rintro ⟨hzO, hzw⟩
                have hzv : z ≠ v := fun h => hv_not (h ▸ hzw)
                have hzu : z ≠ u := fun h => hu_not (h ▸ hzw)
                exact ⟨Or.inl ⟨hzO, by simp [hzv, hzu]⟩, hzv, hzw⟩
            rw [heq]; exact hO w
      obtain ⟨S', hS'T', hS'odd⟩ := ih T' hT'card hT'F O' hO'
      have heS' : e ∉ S' := fun h => (Finset.notMem_erase e T) (hS'T' h)
      refine ⟨insert e S', Finset.insert_subset_iff.mpr ⟨heT, hS'T'.trans (Finset.erase_subset e T)⟩, fun w => ?_⟩
      rw [M.degIn_insert_of_notMem heS' w]
      have hinc_iff : (M.end₁ e = w ∨ M.end₂ e = w) ↔ w ∈ ({v, u} : Finset V) := by
        rw [← hpair_e]; simp [eq_comm]
      by_cases hw : M.end₁ e = w ∨ M.end₂ e = w
      · have hw_vu : w ∈ ({v, u} : Finset V) := hinc_iff.mp hw
        simp only [hw, ↓reduceIte, Nat.odd_add_one, hS'odd w, O', Finset.mem_symmDiff]
        simp [hw_vu]
      · have hw_nvu : w ∉ ({v, u} : Finset V) := fun h => hw (hinc_iff.mpr h)
        simp only [hw, ↓reduceIte, Nat.add_zero, hS'odd w, O', Finset.mem_symmDiff]
        simp [hw_nvu]
    · -- `v ∉ O`: keep `O` unchanged!
      have hO' : ∀ w : V, Even (O ∩ cf_comp (M.toSimpleGraph T') w).card := by
        intro w
        by_cases hwv : w = v
        · subst w
          rw [hcomp_v']
          have hempty : O ∩ {v} = ∅ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨hz, rfl⟩; exact hvO hz
          rw [hempty]; exact ⟨0, rfl⟩
        · rw [hcomp_other w hwv]
          have heq : O ∩ (cf_comp (M.toSimpleGraph T) w).erase v = O ∩ cf_comp (M.toSimpleGraph T) w := by
            ext z; simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => hvO (h ▸ h1), h2⟩⟩
          rw [heq]; exact hO w
      obtain ⟨S', hS'T', hS'odd⟩ := ih T' hT'card hT'F O hO'
      exact ⟨S', hS'T'.trans (Finset.erase_subset e T), hS'odd⟩

/-- **Jaeger Collapsibility Lemma**: if `M` has two edge-disjoint spanning trees `T₁, T₂`, then
`M` is collapsible on `Finset.univ` (for every even-sized `O`, there is a connected spanning
subgraph `H` with odd-degree vertex set `O`). -/
private lemma cf_collapsible_of_two_spanningTrees {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {T₁ T₂ : Finset E}
    (hF₁ : M.IsForest T₁) (hC₁ : (M.toSimpleGraph T₁).Connected)
    (hF₂ : M.IsForest T₂) (hC₂ : (M.toSimpleGraph T₂).Connected)
    (hdisj : Disjoint T₁ T₂)
    (O : Finset V) (hO : Even O.card) :
    ∃ H : Finset E, (M.toSimpleGraph H).Connected ∧ ∀ v : V, Odd (M.degIn H v) ↔ v ∈ O := by
  classical
  have _ := hF₁
  set O₁ : Finset V := Finset.univ.filter fun v : V => Odd (M.degIn T₁ v)
  set O' : Finset V := symmDiff O O₁
  have hO'even : Even O'.card := cf_even_card_symmDiff hO (M.even_card_odd_degIn T₁)
  have hO'comp : ∀ v : V, Even (O' ∩ cf_comp (M.toSimpleGraph T₂) v).card := by
    intro v
    have hall : cf_comp (M.toSimpleGraph T₂) v = Finset.univ := by
      ext w; simp [cf_comp, hC₂ v w]
    rw [hall, Finset.inter_univ]
    exact hO'even
  obtain ⟨S, hST₂, hSodd⟩ := cf_forest_parity M T₂.card T₂ rfl hF₂ O' hO'comp
  have hdisj₁ : Disjoint T₁ S := Disjoint.mono_right hST₂ hdisj
  refine ⟨T₁ ∪ S, hC₁.mono (M.toSimpleGraph_mono Finset.subset_union_left), fun v => ?_⟩
  rw [M.degIn_union_of_disjoint hdisj₁ v, Nat.odd_add]
  have hS := hSodd v
  simp only [O', O₁, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have h2e : Even (M.degIn S v) ↔ ¬Odd (M.degIn S v) :=
    ⟨fun he ho => Nat.not_odd_iff_even.mpr he ho, fun h => Nat.not_odd_iff_even.mp h⟩
  by_cases h1 : Odd (M.degIn T₁ v) <;> by_cases h2 : Odd (M.degIn S v) <;>
    simp [h1, h2, h2e] at hS ⊢ <;> exact hS

/-- **Triangle Collapsibility**: any 3-vertex subset inducing a `C₃` is collapsible. -/
private lemma cf_collapsible_of_triangle {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e₁ e₂ e₃ : E)
    (h1 : (M.end₁ e₁ = a ∧ M.end₂ e₁ = b) ∨ (M.end₁ e₁ = b ∧ M.end₂ e₁ = a))
    (h2 : (M.end₁ e₂ = b ∧ M.end₂ e₂ = c) ∨ (M.end₁ e₂ = c ∧ M.end₂ e₂ = b))
    (h3 : (M.end₁ e₃ = c ∧ M.end₂ e₃ = a) ∨ (M.end₁ e₃ = a ∧ M.end₂ e₃ = c)) :
    M.IsCollapsible ({a, b, c} : Finset V) := by
  set K : Finset V := {a, b, c}
  have haK : a ∈ K := by simp [K]
  have hbK : b ∈ K := by simp [K]
  have hcK : c ∈ K := by simp [K]
  let va : {v : V // v ∈ K} := ⟨a, haK⟩
  let vb : {v : V // v ∈ K} := ⟨b, hbK⟩
  let vc : {v : V // v ∈ K} := ⟨c, hcK⟩
  have hne_ab : va ≠ vb := fun h => hab (congrArg Subtype.val h)
  have hne_ac : va ≠ vc := fun h => hac (congrArg Subtype.val h)
  have hne_bc : vb ≠ vc := fun h => hbc (congrArg Subtype.val h)
  have he1K : M.end₁ e₁ ∈ K ∧ M.end₂ e₁ ∈ K := by rcases h1 with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q, haK, hbK]
  have he2K : M.end₁ e₂ ∈ K ∧ M.end₂ e₂ ∈ K := by rcases h2 with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q, hbK, hcK]
  have he3K : M.end₁ e₃ ∈ K ∧ M.end₂ e₃ ∈ K := by rcases h3 with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q, hcK, haK]
  let f₁ : {e : E // M.end₁ e ∈ K ∧ M.end₂ e ∈ K} := ⟨e₁, he1K⟩
  let f₂ : {e : E // M.end₁ e ∈ K ∧ M.end₂ e ∈ K} := ⟨e₂, he2K⟩
  let f₃ : {e : E // M.end₁ e ∈ K ∧ M.end₂ e ∈ K} := ⟨e₃, he3K⟩
  have hne12 : f₁ ≠ f₂ := by
    intro h; have heq : e₁ = e₂ := congrArg Subtype.val h; subst heq
    rcases h1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases h2 with ⟨p2, q2⟩ | ⟨p2, q2⟩
    · exact hab (p1.symm.trans p2)
    · exact hac (p1.symm.trans p2)
    · exact hac (q1.symm.trans q2)
    · exact hab (q1.symm.trans q2)
  have hne13 : f₁ ≠ f₃ := by
    intro h; have heq : e₁ = e₃ := congrArg Subtype.val h; subst heq
    rcases h1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases h3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
    · exact hac (p1.symm.trans p3)
    · exact hbc (q1.symm.trans q3)
    · exact hbc (p1.symm.trans p3)
    · exact hab (p1.symm.trans p3).symm
  have hne23 : f₂ ≠ f₃ := by
    intro h; have heq : e₂ = e₃ := congrArg Subtype.val h; subst heq
    rcases h2 with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;> rcases h3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
    · exact hbc (p2.symm.trans p3)
    · exact hab (p2.symm.trans p3).symm
    · exact hab (q2.symm.trans q3).symm
    · exact hbc (q2.symm.trans q3)
  let hMK := M.induced K
  have hf1_end : (hMK.end₁ f₁ = va ∧ hMK.end₂ f₁ = vb) ∨ (hMK.end₁ f₁ = vb ∧ hMK.end₂ f₁ = va) := by
    rcases h1 with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl ⟨Subtype.ext p, Subtype.ext q⟩
    · exact Or.inr ⟨Subtype.ext p, Subtype.ext q⟩
  have hf2_end : (hMK.end₁ f₂ = vb ∧ hMK.end₂ f₂ = vc) ∨ (hMK.end₁ f₂ = vc ∧ hMK.end₂ f₂ = vb) := by
    rcases h2 with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl ⟨Subtype.ext p, Subtype.ext q⟩
    · exact Or.inr ⟨Subtype.ext p, Subtype.ext q⟩
  have hf3_end : (hMK.end₁ f₃ = vc ∧ hMK.end₂ f₃ = va) ∨ (hMK.end₁ f₃ = va ∧ hMK.end₂ f₃ = vc) := by
    rcases h3 with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl ⟨Subtype.ext p, Subtype.ext q⟩
    · exact Or.inr ⟨Subtype.ext p, Subtype.ext q⟩
  have hinc_f1 : ∀ v, (hMK.end₁ f₁ = v ∨ hMK.end₂ f₁ = v) ↔ v = va ∨ v = vb := by
    intro v; rcases hf1_end with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q, eq_comm, or_comm]
  have hinc_f2 : ∀ v, (hMK.end₁ f₂ = v ∨ hMK.end₂ f₂ = v) ↔ v = vb ∨ v = vc := by
    intro v; rcases hf2_end with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q, eq_comm, or_comm]
  have hinc_f3 : ∀ v, (hMK.end₁ f₃ = v ∨ hMK.end₂ f₃ = v) ↔ v = vc ∨ v = va := by
    intro v; rcases hf3_end with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q, eq_comm, or_comm]
  have hall_v : ∀ v : {v : V // v ∈ K}, v = va ∨ v = vb ∨ v = vc := by
    rintro ⟨v, hv⟩
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  have hconn_pair : ∀ (x y z : {v : V // v ∈ K}) (S : Finset _),
      (∀ w, w = x ∨ w = y ∨ w = z) →
      (hMK.toSimpleGraph S).Adj x y → (hMK.toSimpleGraph S).Adj y z →
      (hMK.toSimpleGraph S).Connected := by
    intro x y z S hall hxy hyz
    have : Nonempty {v : V // v ∈ K} := ⟨x⟩
    refine ⟨fun p q => ?_⟩
    have hto : ∀ w, (hMK.toSimpleGraph S).Reachable y w := fun w => by
      rcases hall w with rfl | rfl | rfl
      · exact hxy.symm.reachable
      · exact SimpleGraph.Reachable.refl _
      · exact hyz.reachable
    exact (hto p).symm.trans (hto q)
  intro O hO
  have hO_eq : O = ({va, vb, vc} : Finset {v : V // v ∈ K}).filter (· ∈ O) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx => ⟨hall_v x, hx⟩, fun h => h.2⟩
  have hOcard : O.card = (if va ∈ O then 1 else 0) + (if vb ∈ O then 1 else 0) + (if vc ∈ O then 1 else 0) := by
    conv_lhs => rw [hO_eq]
    rw [Finset.card_filter, Finset.sum_insert (by simp [hne_ab, hne_ac]),
      Finset.sum_insert (by simp [hne_bc]), Finset.sum_singleton]
    omega
  obtain ⟨m, hm⟩ := hO
  have hperm_acb : ∀ w : {v : V // v ∈ K}, w = va ∨ w = vc ∨ w = vb := fun w => by
    rcases hall_v w with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have hperm_bac : ∀ w : {v : V // v ∈ K}, w = vb ∨ w = va ∨ w = vc := fun w => by
    rcases hall_v w with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  by_cases hA : va ∈ O <;> by_cases hB : vb ∈ O <;> by_cases hC : vc ∈ O
  · simp only [hA, hB, hC, ↓reduceIte] at hOcard; omega
  · have hc : (hMK.toSimpleGraph {f₂, f₃}).Connected :=
      hconn_pair va vc vb {f₂, f₃} hperm_acb ⟨f₃, by simp, hf3_end.symm⟩ ⟨f₂, by simp, hf2_end.symm⟩
    refine ⟨{f₂, f₃}, hc, fun v => ?_⟩
    rw [hMK.degIn_insert_of_notMem (by simp [hne23]), hMK.degIn_singleton]
    simp only [hinc_f2, hinc_f3]
    rcases hall_v v with rfl | rfl | rfl <;>
      simp [hne_ab, hne_ac, hne_bc, hne_ab.symm, hne_ac.symm, hne_bc.symm, hA, hB, hC]
  · have hc : (hMK.toSimpleGraph {f₁, f₂}).Connected :=
      hconn_pair va vb vc {f₁, f₂} hall_v ⟨f₁, by simp, hf1_end⟩ ⟨f₂, by simp, hf2_end⟩
    refine ⟨{f₁, f₂}, hc, fun v => ?_⟩
    rw [hMK.degIn_insert_of_notMem (by simp [hne12]), hMK.degIn_singleton]
    simp only [hinc_f1, hinc_f2]
    rcases hall_v v with rfl | rfl | rfl <;>
      simp [hne_ab, hne_ac, hne_bc, hne_ab.symm, hne_ac.symm, hne_bc.symm, hA, hB, hC]
  · simp only [hA, hB, hC, ↓reduceIte] at hOcard; omega
  · have hc : (hMK.toSimpleGraph {f₁, f₃}).Connected :=
      hconn_pair vb va vc {f₁, f₃} hperm_bac ⟨f₁, by simp, hf1_end.symm⟩ ⟨f₃, by simp, hf3_end.symm⟩
    refine ⟨{f₁, f₃}, hc, fun v => ?_⟩
    rw [hMK.degIn_insert_of_notMem (by simp [hne13]), hMK.degIn_singleton]
    simp only [hinc_f1, hinc_f3]
    rcases hall_v v with rfl | rfl | rfl <;>
      simp [hne_ab, hne_ac, hne_bc, hne_ab.symm, hne_ac.symm, hne_bc.symm, hA, hB, hC]
  · simp only [hA, hB, hC, ↓reduceIte] at hOcard; omega
  · simp only [hA, hB, hC, ↓reduceIte] at hOcard; omega
  · have hc : (hMK.toSimpleGraph {f₁, f₂, f₃}).Connected :=
      hconn_pair va vb vc {f₁, f₂, f₃} hall_v ⟨f₁, by simp, hf1_end⟩ ⟨f₂, by simp, hf2_end⟩
    refine ⟨{f₁, f₂, f₃}, hc, fun v => ?_⟩
    rw [hMK.degIn_insert_of_notMem (by simp [hne12, hne13]),
      hMK.degIn_insert_of_notMem (by simp [hne23]), hMK.degIn_singleton]
    simp only [hinc_f1, hinc_f2, hinc_f3]
    rcases hall_v v with rfl | rfl | rfl <;>
      simp [hne_ab, hne_ac, hne_bc, hne_ab.symm, hne_ac.symm, hne_bc.symm, hA, hB, hC]

/-! #### Contraction of a Vertex Subset `K` -/

private def cf_contractProj {V : Type*} [DecidableEq V] (K : Finset V) (v : V) :
    Option {x : V // x ∉ K} :=
  if h : v ∈ K then none else some ⟨v, h⟩

private def MGraph.contract {V E : Type*} [DecidableEq V] (M : MGraph V E) (K : Finset V) :
    MGraph (Option {x : V // x ∉ K}) {e : E // ¬(M.end₁ e ∈ K ∧ M.end₂ e ∈ K)} where
  end₁ e := cf_contractProj K (M.end₁ e.1)
  end₂ e := cf_contractProj K (M.end₂ e.1)
  ne e h := by
    dsimp only [cf_contractProj] at h
    by_cases h1 : M.end₁ e.1 ∈ K <;> by_cases h2 : M.end₂ e.1 ∈ K
    · exact e.2 ⟨h1, h2⟩
    · simp only [h1, h2, ↓reduceDIte] at h; cases h
    · simp only [h1, h2, ↓reduceDIte] at h; cases h
    · simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h
      exact M.ne e.1 h

private lemma cf_supereulerian_of_contract_collapsible {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) {K : Finset V} (hKcol : M.IsCollapsible K)
    (hsup : (M.contract K).Supereulerian) : M.Supereulerian := by
  obtain ⟨S', hS'conn, hS'even⟩ := hsup
  let S_out : Finset E := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  -- For `v ∉ K`, `degIn S_out v = (contract K).degIn S' (some ⟨v, hv⟩)`.
  have hdeg_out : ∀ (v : V) (hv : v ∉ K),
      M.degIn S_out v = (M.contract K).degIn S' (some ⟨v, hv⟩) := by
    intro v hv
    unfold MGraph.degIn
    refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
    · have he' := (Finset.mem_filter.mp he).1
      obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he'
      exact e'.2
    · intro e he
      obtain ⟨he_map, hinc⟩ := Finset.mem_filter.mp he
      obtain ⟨e', he'S', rfl⟩ := Finset.mem_map.mp he_map
      simp only [Finset.mem_filter]
      refine ⟨he'S', ?_⟩
      dsimp only [MGraph.contract, cf_contractProj]
      rcases hinc with h1 | h2
      · left; dsimp at h1; simp [h1, hv]
      · right; dsimp at h2; simp [h2, hv]
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro e' he'
      obtain ⟨he'S', hinc⟩ := Finset.mem_filter.mp he'
      refine ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨e', he'S', rfl⟩, ?_⟩, rfl⟩
      dsimp only [MGraph.contract, cf_contractProj] at hinc
      rcases hinc with h1 | h2
      · by_cases hm : M.end₁ e'.1 ∈ K
        · simp only [hm, ↓reduceDIte] at h1; cases h1
        · simp only [hm, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h1
          exact Or.inl h1
      · by_cases hm : M.end₂ e'.1 ∈ K
        · simp only [hm, ↓reduceDIte] at h2; cases h2
        · simp only [hm, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h2
          exact Or.inr h2
  -- Sum of `degIn S_out v` over `v ∈ K` equals `(contract K).degIn S' none`!
  have hsum_K : ∑ v : {x : V // x ∈ K}, M.degIn S_out v.1 = (M.contract K).degIn S' none := by
    have hnone_filt : (S'.filter fun e => (M.contract K).end₁ e = none ∨ (M.contract K).end₂ e = none).card =
        ∑ v : {x : V // x ∈ K}, (S'.filter fun e => M.end₁ e.1 = v.1 ∨ M.end₂ e.1 = v.1).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨heS', hinc⟩
          dsimp only [MGraph.contract, cf_contractProj] at hinc
          rcases hinc with h1 | h2
          · by_cases hm : M.end₁ e.1 ∈ K
            · exact ⟨⟨M.end₁ e.1, hm⟩, heS', Or.inl rfl⟩
            · simp only [hm, ↓reduceDIte] at h1; cases h1
          · by_cases hm : M.end₂ e.1 ∈ K
            · exact ⟨⟨M.end₂ e.1, hm⟩, heS', Or.inr rfl⟩
            · simp only [hm, ↓reduceDIte] at h2; cases h2
        · rintro ⟨⟨v, hvK⟩, heS', hinc⟩
          refine ⟨heS', ?_⟩
          dsimp only [MGraph.contract, cf_contractProj]
          rcases hinc with h1 | h2
          · left; simp [h1, hvK]
          · right; simp [h2, hvK]
      · intro v₁ _ v₂ _ hne
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        have hi1 := (Finset.mem_filter.mp h1).2
        have hi2 := (Finset.mem_filter.mp h2).2
        rcases hi1 with p1 | p1 <;> rcases hi2 with p2 | p2
        · exact hne (Subtype.ext (p1.symm.trans p2))
        · exact e.2 ⟨p1 ▸ v₁.2, p2 ▸ v₂.2⟩
        · exact e.2 ⟨p2 ▸ v₂.2, p1 ▸ v₁.2⟩
        · exact hne (Subtype.ext (p1.symm.trans p2))
    rw [MGraph.degIn, hnone_filt]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold MGraph.degIn
    refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
    · obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp he).1
      exact e'.2
    · intro e he
      obtain ⟨he_map, hinc⟩ := Finset.mem_filter.mp he
      obtain ⟨e', he'S', rfl⟩ := Finset.mem_map.mp he_map
      exact Finset.mem_filter.mpr ⟨he'S', hinc⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro e' he'
      obtain ⟨he'S', hinc⟩ := Finset.mem_filter.mp he'
      exact ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨e', he'S', rfl⟩, hinc⟩, rfl⟩
  let O : Finset {x : V // x ∈ K} := Finset.univ.filter fun v => Odd (M.degIn S_out v.1)
  have hOeven : Even O.card := by
    have hsum_even : Even (∑ v : {x : V // x ∈ K}, M.degIn S_out v.1) := by
      rw [hsum_K]; exact hS'even none
    have hmod : ∀ (s : Finset {x : V // x ∈ K}),
        (∑ v ∈ s, M.degIn S_out v.1) % 2 = (s.filter fun v => Odd (M.degIn S_out v.1)).card % 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.filter_insert]
        by_cases hodd : Odd (M.degIn S_out a.1)
        · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]
          obtain ⟨m, hm⟩ := hodd; omega
        · simp only [hodd, ↓reduceIte]
          have hev : Even (M.degIn S_out a.1) := Nat.not_odd_iff_even.mp hodd
          obtain ⟨m, hm⟩ := hev; omega
    have h0 := hmod Finset.univ
    obtain ⟨m, hm⟩ := hsum_even
    change Even (Finset.univ.filter fun v : {x : V // x ∈ K} => Odd (M.degIn S_out v.1)).card
    exact Nat.even_iff.mpr (by omega)
  obtain ⟨S_K, hSKconn, hSKodd⟩ := hKcol O hOeven
  let S_in : Finset E := S_K.map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj : Disjoint S_out S_in := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨e1, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨e2, _, heq⟩ := Finset.mem_map.mp h2
    dsimp at heq
    exact e1.2 (heq ▸ e2.2)
  have hdeg_in_K : ∀ (v : {x : V // x ∈ K}), M.degIn S_in v.1 = (M.induced K).degIn S_K v := by
    intro v
    unfold MGraph.degIn
    refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
    · obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp he).1
      exact e'.2
    · intro e he
      obtain ⟨he_map, hinc⟩ := Finset.mem_filter.mp he
      obtain ⟨e', he'SK, rfl⟩ := Finset.mem_map.mp he_map
      refine Finset.mem_filter.mpr ⟨he'SK, ?_⟩
      rcases hinc with h1 | h2
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext h2)
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro e' he'
      obtain ⟨he'SK, hinc⟩ := Finset.mem_filter.mp he'
      refine ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨e', he'SK, rfl⟩, ?_⟩, rfl⟩
      rcases hinc with h1 | h2
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val h2)
  have hdeg_in_out : ∀ (v : V), v ∉ K → M.degIn S_in v = 0 := by
    intro v hv
    unfold MGraph.degIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hinc
    obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
    rcases hinc with h1 | h2
    · exact hv (h1 ▸ e'.2.1)
    · exact hv (h2 ▸ e'.2.2)
  refine ⟨S_out ∪ S_in, ?_, ?_⟩
  · -- Connectivity of `S_out ∪ S_in`
    have hK_reach : ∀ {x y : V} (hx : x ∈ K) (hy : y ∈ K),
        (M.toSimpleGraph (S_out ∪ S_in)).Reachable x y := by
      intro x y hx hy
      obtain ⟨p⟩ := hSKconn ⟨x, hx⟩ ⟨y, hy⟩
      have hwalk : ∀ {a b : {v : V // v ∈ K}},
          ((M.induced K).toSimpleGraph S_K).Walk a b →
          (M.toSimpleGraph (S_out ∪ S_in)).Reachable a.1 b.1 := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih =>
          obtain ⟨e', he'SK, hend⟩ := hadj
          have hadjM : (M.toSimpleGraph (S_out ∪ S_in)).Adj _ _ :=
            ⟨e'.1, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e', he'SK, rfl⟩),
              by rcases hend with ⟨p1, p2⟩ | ⟨p1, p2⟩
                 · exact Or.inl ⟨congrArg Subtype.val p1, congrArg Subtype.val p2⟩
                 · exact Or.inr ⟨congrArg Subtype.val p1, congrArg Subtype.val p2⟩⟩
          exact hadjM.reachable.trans ih
      exact hwalk p
    have hfiber : ∀ {x y : V}, cf_contractProj K x = cf_contractProj K y →
        (M.toSimpleGraph (S_out ∪ S_in)).Reachable x y := by
      intro x y h
      dsimp only [cf_contractProj] at h
      by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
      · exact hK_reach hx hy
      · simp only [hx, hy, ↓reduceDIte] at h; cases h
      · simp only [hx, hy, ↓reduceDIte] at h; cases h
      · simp only [hx, hy, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h
        rw [h]
    have : Nonempty V := by
      obtain ⟨v⟩ := hSKconn.nonempty
      exact ⟨v.1⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨w⟩ := hS'conn (cf_contractProj K x) (cf_contractProj K y)
    have hlift : ∀ {p q : Option {z : V // z ∉ K}},
        ((M.contract K).toSimpleGraph S').Walk p q →
        ∀ a b : V, cf_contractProj K a = p → cf_contractProj K b = q →
        (M.toSimpleGraph (S_out ∪ S_in)).Reachable a b := by
      intro p q walk
      induction walk with
      | nil => intro a b ha hb; exact hfiber (ha.trans hb.symm)
      | @cons p r q hadj rest ih =>
        intro a b ha hb
        obtain ⟨e', he'S', hend⟩ := hadj
        have heM : e'.1 ∈ S_out ∪ S_in := Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e', he'S', rfl⟩)
        rcases hend with ⟨hp, hr⟩ | ⟨hr, hp⟩
        · exact ((hfiber (ha.trans hp.symm)).trans
            (SimpleGraph.Adj.reachable (G := M.toSimpleGraph (S_out ∪ S_in)) ⟨e'.1, heM, Or.inl ⟨rfl, rfl⟩⟩)).trans
            (ih (M.end₂ e'.1) b hr hb)
        · exact ((hfiber (ha.trans hp.symm)).trans
            (SimpleGraph.Adj.reachable (G := M.toSimpleGraph (S_out ∪ S_in)) ⟨e'.1, heM, Or.inr ⟨rfl, rfl⟩⟩)).trans
            (ih (M.end₁ e'.1) b hr hb)
    exact hlift w x y rfl rfl
  · -- Even degrees at every vertex `v : V`
    intro v
    rw [M.degIn_union_of_disjoint hdisj v]
    by_cases hv : v ∈ K
    · rw [hdeg_in_K ⟨v, hv⟩]
      have hodd_iff : Odd ((M.induced K).degIn S_K ⟨v, hv⟩) ↔ Odd (M.degIn S_out v) := by
        simpa [O] using hSKodd ⟨v, hv⟩
      by_cases ho : Odd (M.degIn S_out v)
      · exact Odd.add_odd ho (hodd_iff.mpr ho)
      · have he1 : Even (M.degIn S_out v) := Nat.not_odd_iff_even.mp ho
        have he2 : Even ((M.induced K).degIn S_K ⟨v, hv⟩) :=
          Nat.not_odd_iff_even.mp (fun h => ho (hodd_iff.mp h))
        exact Even.add he1 he2
    · rw [hdeg_in_out v hv, Nat.add_zero, hdeg_out v hv]
      exact hS'even (some ⟨v, hv⟩)

private lemma cf_is3EdgeConn_contract {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) {K : Finset V} (hK : K.Nonempty) (h3 : M.Is3EdgeConn) :
    (M.contract K).Is3EdgeConn := by
  intro A' hA'ne hA'univ
  let A : Finset V := Finset.univ.filter fun v => cf_contractProj K v ∈ A'
  have hsurj : Function.Surjective (cf_contractProj K) := by
    rintro (_ | ⟨v, hv⟩)
    · obtain ⟨k, hk⟩ := hK
      exact ⟨k, by simp [cf_contractProj, hk]⟩
    · exact ⟨v, by simp [cf_contractProj, hv]⟩
  have hAne : A.Nonempty := by
    obtain ⟨w, hw⟩ := hA'ne
    obtain ⟨v, rfl⟩ := hsurj w
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hw⟩⟩
  have hAuniv : A ≠ Finset.univ := by
    intro h
    apply hA'univ
    ext w
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨v, rfl⟩ := hsurj w
    have : v ∈ A := h ▸ Finset.mem_univ v
    exact (Finset.mem_filter.mp this).2
  have hle : M.cutSize A = (M.contract K).cutSize A' := by
    unfold MGraph.cutSize
    refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
    · have hcr := (Finset.mem_filter.mp he).2
      rintro ⟨h1, h2⟩
      have h1' : cf_contractProj K (M.end₁ e) = none := by simp [cf_contractProj, h1]
      have h2' : cf_contractProj K (M.end₂ e) = none := by simp [cf_contractProj, h2]
      rcases hcr with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2' ▸ h1' ▸ (Finset.mem_filter.mp ha).2⟩)
      · exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1' ▸ h2' ▸ (Finset.mem_filter.mp hb).2⟩)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simpa [A, MGraph.contract] using he
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro e' he'
      refine ⟨e'.1, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      simpa [A, MGraph.contract] using he'
  rw [← hle]
  exact h3 A hAne hAuniv

private lemma cf_noSimplePath_contract {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) {K : Finset V} {m : ℕ}
    (hKconn : ((M.induced K).toSimpleGraph Finset.univ).Connected)
    (hnoP : M.NoSimplePath m) :
    (M.contract K).NoSimplePath m := by
  classical
  intro L' hnd' hch'
  have hpinj : ∀ {a b : V}, a ∉ K → cf_contractProj K b = cf_contractProj K a → b = a := by
    intro a b ha h
    dsimp only [cf_contractProj] at h
    by_cases hb : b ∈ K
    · simp only [hb, ha, ↓reduceDIte] at h; cases h
    · simp only [hb, ha, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h; exact h
  have hlift_out : ∀ (Q' : List (Option {x : V // x ∉ K})),
      Q'.Nodup → Q'.IsChain ((M.contract K).toSimpleGraph Finset.univ).Adj → none ∉ Q' →
      ∃ Q : List V, Q.length = Q'.length ∧ Q.Nodup ∧ Q.IsChain (M.toSimpleGraph Finset.univ).Adj ∧
        (∀ x ∈ Q, x ∉ K ∧ cf_contractProj K x ∈ Q') ∧
        (∀ (hQ : Q ≠ []) (hQ' : Q' ≠ []),
          cf_contractProj K (Q.head hQ) = Q'.head hQ' ∧
          cf_contractProj K (Q.getLast hQ) = Q'.getLast hQ') := by
    intro Q' hQ'nd hQ'ch hnone
    let f : Option {x : V // x ∉ K} → V := fun o =>
      match o with
      | some x => x.1
      | none => (hKconn.nonempty.some).1
    let Q := Q'.map f
    have hproj : ∀ o ∈ Q', cf_contractProj K (f o) = o := by
      intro o ho
      cases o with
      | none => exact (hnone ho).elim
      | some x => simp [f, cf_contractProj, x.2]
    refine ⟨Q, List.length_map f, ?_, ?_, ?_, ?_⟩
    · refine hQ'nd.map_on ?_
      intro a ha b hb hab
      rw [← hproj a ha, ← hproj b hb, hab]
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [Q, List.length_map] at hi
      have hstep := List.isChain_iff_getElem.mp hQ'ch i hi
      obtain ⟨e', _, hend⟩ := hstep
      have hpi := hproj (Q'[i]'(by omega)) (List.getElem_mem _)
      have hpi1 := hproj (Q'[i + 1]'hi) (List.getElem_mem _)
      simp only [Q, List.getElem_map]
      have hfa : f (Q'[i]'(by omega)) ∉ K := by
        cases hq : Q'[i]'(by omega) with
        | none => exact (hnone (hq ▸ List.getElem_mem _)).elim
        | some x => exact x.2
      have hfb : f (Q'[i + 1]'hi) ∉ K := by
        cases hq : Q'[i + 1]'hi with
        | none => exact (hnone (hq ▸ List.getElem_mem _)).elim
        | some x => exact x.2
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e'.1, Finset.mem_univ _, Or.inl ⟨hpinj hfa (h1.trans hpi.symm), hpinj hfb (h2.trans hpi1.symm)⟩⟩
      · exact ⟨e'.1, Finset.mem_univ _, Or.inr ⟨hpinj hfb (h1.trans hpi1.symm), hpinj hfa (h2.trans hpi.symm)⟩⟩
    · intro x hx
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
      refine ⟨?_, (hproj o ho).symm ▸ ho⟩
      cases o with
      | none => exact (hnone ho).elim
      | some y => exact y.2
    · intro hQ hQ'
      refine ⟨?_, ?_⟩
      · simp only [Q, List.head_map]; exact hproj _ (List.head_mem hQ')
      · simp only [Q, List.getLast_map]; exact hproj _ (List.getLast_mem hQ')
  -- Helper: an edge in `M.contract K` between `none` and `cf_contractProj K u` (`u ∉ K`) lifts to `k ∈ K` with `M`-adj `k ~ u`.
  have hlift_none_edge : ∀ {u : V}, u ∉ K →
      ((M.contract K).toSimpleGraph Finset.univ).Adj none (cf_contractProj K u) →
      ∃ k : {x : V // x ∈ K}, (M.toSimpleGraph Finset.univ).Adj k.1 u := by
    intro u hu ⟨e', _, hend⟩
    have hnone_K : ∀ x : V, cf_contractProj K x = none → x ∈ K := by
      intro x hx; dsimp only [cf_contractProj] at hx
      by_cases h : x ∈ K
      · exact h
      · simp only [h, ↓reduceDIte] at hx; cases hx
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨M.end₁ e'.1, hnone_K _ h1⟩, e'.1, Finset.mem_univ _, Or.inl ⟨rfl, hpinj hu h2⟩⟩
    · exact ⟨⟨M.end₂ e'.1, hnone_K _ h2⟩, e'.1, Finset.mem_univ _, Or.inr ⟨hpinj hu h1, rfl⟩⟩
  by_cases hnone : none ∈ L'
  · obtain ⟨A', B', hL'eq⟩ := List.append_of_mem hnone
    subst hL'eq
    have hnd_app := List.nodup_append.mp hnd'
    have hndA' : A'.Nodup := hnd_app.1
    have hndB' : B'.Nodup := (List.nodup_cons.mp hnd_app.2.1).2
    have hnoneA' : none ∉ A' := fun h => hnd_app.2.2 none h none (List.mem_cons_self ..) rfl
    have hnoneB' : none ∉ B' := (List.nodup_cons.mp hnd_app.2.1).1
    have hdisjAB' : ∀ x ∈ A', x ∉ B' := fun x hxA hxB =>
      hnd_app.2.2 x hxA x (List.mem_cons_of_mem none hxB) rfl
    have hchA' : A'.IsChain ((M.contract K).toSimpleGraph Finset.univ).Adj :=
      hch'.prefix (List.prefix_append A' (none :: B'))
    have hch_nB' : (none :: B').IsChain ((M.contract K).toSimpleGraph Finset.univ).Adj :=
      hch'.suffix (List.suffix_append A' (none :: B'))
    have hchB' : B'.IsChain ((M.contract K).toSimpleGraph Finset.univ).Adj :=
      (List.isChain_cons.mp hch_nB').2
    obtain ⟨A, hAlen, hAnd, hAch, hAout, hAends⟩ := hlift_out A' hndA' hchA' hnoneA'
    obtain ⟨B, hBlen, hBnd, hBch, hBout, hBends⟩ := hlift_out B' hndB' hchB' hnoneB'
    have hdisjAB : ∀ x ∈ A, x ∉ B := fun x hxA hxB =>
      hdisjAB' _ (hAout x hxA).2 (hBout x hxB).2
    -- Choose endpoints `k₁, k₂ ∈ K` connecting to `A` (if nonempty) and `B` (if nonempty).
    obtain ⟨k₀⟩ := hKconn.nonempty
    have hex_k1 : ∃ k₁ : {x : V // x ∈ K},
        ∀ hA : A ≠ [], (M.toSimpleGraph Finset.univ).Adj (A.getLast hA) k₁.1 := by
      by_cases hA : A = []
      · exact ⟨k₀, fun h => (h hA).elim⟩
      · have hA' : A' ≠ [] := fun h => hA (List.eq_nil_of_length_eq_zero (by rw [hAlen, h]; rfl))
        have hadj' : ((M.contract K).toSimpleGraph Finset.univ).Adj (A'.getLast hA') none := by
          have hrel := (List.isChain_append.mp hch').2.2
          exact hrel (A'.getLast hA') (by rw [Option.mem_def, List.getLast?_eq_some_getLast hA'])
            none (by simp)
        have hprojA := (hAends hA hA').2
        have hlast_out : A.getLast hA ∉ K := (hAout _ (List.getLast_mem hA)).1
        obtain ⟨k₁, hk1⟩ := hlift_none_edge hlast_out (hprojA ▸ hadj'.symm)
        exact ⟨k₁, fun _ => hk1.symm⟩
    have hex_k2 : ∃ k₂ : {x : V // x ∈ K},
        ∀ hB : B ≠ [], (M.toSimpleGraph Finset.univ).Adj k₂.1 (B.head hB) := by
      by_cases hB : B = []
      · exact ⟨k₀, fun h => (h hB).elim⟩
      · have hB' : B' ≠ [] := fun h => hB (List.eq_nil_of_length_eq_zero (by rw [hBlen, h]; rfl))
        have hadj' : ((M.contract K).toSimpleGraph Finset.univ).Adj none (B'.head hB') := by
          have hstep := List.isChain_iff_getElem.mp hch_nB' 0 (by simp; exact List.length_pos_of_ne_nil hB')
          rw [List.head_eq_getElem_zero hB']
          simpa using hstep
        have hprojB := (hBends hB hB').1
        have hhead_out : B.head hB ∉ K := (hBout _ (List.head_mem hB)).1
        obtain ⟨k₂, hk2⟩ := hlift_none_edge hhead_out (hprojB ▸ hadj')
        exact ⟨k₂, fun _ => hk2⟩
    obtain ⟨k₁, hk1⟩ := hex_k1
    obtain ⟨k₂, hk2⟩ := hex_k2
    obtain ⟨wK⟩ := hKconn k₁ k₂
    let pK := wK.toPath
    let PK : List V := pK.1.support.map Subtype.val
    have hPK_ne : PK ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [PK, List.length_map, List.length_nil] at this
      exact pK.1.support_ne_nil (List.eq_nil_of_length_eq_zero this)
    have hPK_len : 1 ≤ PK.length := List.length_pos_of_ne_nil hPK_ne
    have hPK_nd : PK.Nodup := pK.2.support_nodup.map Subtype.val_injective
    have hPK_inK : ∀ x ∈ PK, x ∈ K := by
      intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2
    have hPK_head : PK.head hPK_ne = k₁.1 := by
      change (pK.1.support.map Subtype.val).head hPK_ne = k₁.1
      rw [List.head_map, Walk.head_support]
    have hPK_last : PK.getLast hPK_ne = k₂.1 := by
      change (pK.1.support.map Subtype.val).getLast hPK_ne = k₂.1
      rw [List.getLast_map, Walk.getLast_support]
    have hPK_ch : PK.IsChain (M.toSimpleGraph Finset.univ).Adj := by
      have hwalk_ch : ∀ {a b : {x : V // x ∈ K}} (q : ((M.induced K).toSimpleGraph Finset.univ).Walk a b),
          (q.support.map Subtype.val).IsChain (M.toSimpleGraph Finset.univ).Adj := by
        intro a b q
        induction q with
        | nil => simp
        | @cons u v w hadj rest ih =>
          rw [Walk.support_cons, List.map_cons]
          obtain ⟨e', _, hend⟩ := hadj
          have hadjM : (M.toSimpleGraph Finset.univ).Adj u.1 v.1 :=
            ⟨e'.1, Finset.mem_univ _, by
              rcases hend with ⟨p1, p2⟩ | ⟨p1, p2⟩
              · exact Or.inl ⟨congrArg Subtype.val p1, congrArg Subtype.val p2⟩
              · exact Or.inr ⟨congrArg Subtype.val p1, congrArg Subtype.val p2⟩⟩
          have hne_rest : rest.support.map Subtype.val ≠ [] := by
            intro h; have := congrArg List.length h
            simp only [List.length_map, List.length_nil] at this
            exact rest.support_ne_nil (List.eq_nil_of_length_eq_zero this)
          cases hreq : rest.support.map Subtype.val with
          | nil => exact (hne_rest hreq).elim
          | cons r0 rt =>
            have hr0 : r0 = v.1 := by
              have h1 : (rest.support.map Subtype.val).head hne_rest = r0 := by simp [hreq]
              rw [List.head_map, Walk.head_support] at h1; exact h1.symm
            exact List.isChain_cons_cons.mpr ⟨hr0 ▸ hadjM, hreq ▸ ih⟩
      exact hwalk_ch pK.1
    let L : List V := A ++ PK ++ B
    have hL_nd : L.Nodup := by
      simp only [L, List.nodup_append]
      refine ⟨⟨hAnd, hPK_nd, fun a ha b hb heq => (hAout a ha).1 (heq ▸ hPK_inK b hb)⟩, hBnd, ?_⟩
      intro a ha b hb heq
      rcases List.mem_append.mp ha with haA | haP
      · exact hdisjAB a haA (heq ▸ hb)
      · exact (hBout b hb).1 (heq ▸ hPK_inK a haP)
    have hL_ch : L.IsChain (M.toSimpleGraph Finset.univ).Adj := by
      have hAP : (A ++ PK).IsChain (M.toSimpleGraph Finset.univ).Adj := by
        rw [List.isChain_append]
        refine ⟨hAch, hPK_ch, fun x hx y hy => ?_⟩
        by_cases hA : A = []
        · simp [hA] at hx
        · rw [Option.mem_def, List.getLast?_eq_some_getLast hA] at hx
          rw [Option.mem_def, List.head?_eq_some_head hPK_ne] at hy
          rw [← Option.some.inj hx, ← Option.some.inj hy, hPK_head]
          exact hk1 hA
      rw [show L = (A ++ PK) ++ B from rfl, List.isChain_append]
      refine ⟨hAP, hBch, fun x hx y hy => ?_⟩
      by_cases hB : B = []
      · simp [hB] at hy
      · have hAP_ne : A ++ PK ≠ [] := List.append_ne_nil_of_right_ne_nil A hPK_ne
        rw [Option.mem_def, List.getLast?_eq_some_getLast hAP_ne, List.getLast_append_of_ne_nil _ hPK_ne, hPK_last] at hx
        rw [Option.mem_def, List.head?_eq_some_head hB] at hy
        rw [← Option.some.inj hx, ← Option.some.inj hy]
        exact hk2 hB
    have hL_len_lt : L.length < m := hnoP L hL_nd hL_ch
    have hlen_ge : (A' ++ none :: B').length ≤ L.length := by
      simp only [L, List.length_append, List.length_cons, hAlen, hBlen]; omega
    omega
  · obtain ⟨Q, hQlen, hQnd, hQch, _, _⟩ := hlift_out L' hnd' hch' hnone
    rw [← hQlen]
    exact hnoP Q hQnd hQch

/-! #### Nash-Williams–Tutte 2-Spanning-Tree Packing -/

/-- Shortest chain in a relation `R` from `Start` to `Goal` (also has no forward shortcuts!). -/
private lemma cf_exists_min_chain {β : Type*}
    (R : β → β → Prop) (Start Goal : β → Prop)
    (hEx : ∃ (P : List β) (hP : P ≠ []), P.IsChain R ∧ Start (P.head hP) ∧ Goal (P.getLast hP)) :
    ∃ (P : List β) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain R ∧ Start (P.head hP) ∧ Goal (P.getLast hP) ∧
      (∀ (i : ℕ) (hi : i < P.length), 0 < i → ¬Start P[i]) ∧
      (∀ (i : ℕ) (hi : i < P.length), i + 1 < P.length → ¬Goal P[i]) ∧
      (∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 1 < j → ¬R P[i] P[j]) := by
  classical
  let Good (n : ℕ) : Prop :=
    ∃ (P : List β) (hP : P ≠ []), P.length = n ∧ P.IsChain R ∧ Start (P.head hP) ∧ Goal (P.getLast hP)
  have hExN : ∃ n, Good n := by
    obtain ⟨P, hP, hch, hs, hg⟩ := hEx
    exact ⟨P.length, P, hP, rfl, hch, hs, hg⟩
  let n0 := Nat.find hExN
  obtain ⟨P, hP, hPlen, hch, hs, hg⟩ := Nat.find_spec hExN
  have hmin : ∀ m < n0, ¬Good m := fun m hm => Nat.find_min hExN hm
  have hnd : P.Nodup := by
    by_contra hnot
    have hex_dup : ∀ (L : List β), ¬L.Nodup →
        ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i] = L[j] := by
      intro L
      induction L with
      | nil => intro h; exact (h List.nodup_nil).elim
      | cons a t ih =>
        intro hnot'
        rw [List.nodup_cons] at hnot'
        by_cases hat : a ∈ t
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hat
          exact ⟨0, k + 1, by simp, by simp [hk], Nat.succ_pos k, rfl⟩
        · obtain ⟨i, j, hi, hj, hij, heq⟩ := ih (fun h => hnot' ⟨hat, h⟩)
          exact ⟨i + 1, j + 1, by simp [hi], by simp [hj], by omega, heq⟩
    obtain ⟨i, j, hi, hj, hij, heq⟩ := hex_dup P hnot
    let P1 := P.take i
    let P2 := P.drop j
    have hP1len : P1.length = i := by simp [P1]; omega
    have hP2len : P2.length = P.length - j := List.length_drop
    have hP2ne : P2 ≠ [] := by intro h; simp [h] at hP2len; omega
    have hP12ne : P1 ++ P2 ≠ [] := List.append_ne_nil_of_right_ne_nil P1 hP2ne
    have hch12 : (P1 ++ P2).IsChain R := by
      rw [List.isChain_append]
      refine ⟨hch.prefix (List.take_prefix i P), hch.suffix (List.drop_suffix j P), fun x hx y hy => ?_⟩
      have hi0 : 0 < i := by
        by_contra h0; have : i = 0 := by omega
        simp [P1, this] at hx
      have hP1ne : P1 ≠ [] := by intro h; simp [h] at hP1len; omega
      rw [Option.mem_def, List.getLast?_eq_some_getLast hP1ne] at hx
      rw [Option.mem_def, List.head?_eq_some_head hP2ne] at hy
      have hxEq : x = P[i - 1]'(by omega) := by
        rw [← Option.some.inj hx, List.getLast_eq_getElem hP1ne]
        simp only [hP1len, P1, List.getElem_take]
      have hyEq : y = P[j]'hj := by
        rw [← Option.some.inj hy, List.head_eq_getElem_zero hP2ne]
        simp only [P2, List.getElem_drop, Nat.add_zero]
      rw [hxEq, hyEq, ← heq]
      have := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
      simpa [show i - 1 + 1 = i by omega] using this
    have hhead12 : (P1 ++ P2).head hP12ne = P.head hP := by
      cases i with
      | zero =>
        simp only [P1, List.take_zero, List.nil_append]
        rw [List.head_eq_getElem_zero hP2ne, List.head_eq_getElem_zero hP]
        simp only [P2, List.getElem_drop, Nat.add_zero]; exact heq.symm
      | succ i' =>
        have hP1ne : P1 ≠ [] := by intro h; simp [h] at hP1len
        rw [List.head_append_of_ne_nil hP1ne, List.head_eq_getElem_zero hP1ne,
          List.head_eq_getElem_zero hP]
        simp [P1]
    have hlast12 : (P1 ++ P2).getLast hP12ne = P.getLast hP := by
      rw [List.getLast_append_of_ne_nil _ hP2ne, List.getLast_eq_getElem hP2ne,
        List.getLast_eq_getElem hP]
      simp only [hP2len, P2, List.getElem_drop]; congr 1; omega
    exact hmin _ (by simp [hP1len, hP2len]; omega) ⟨P1 ++ P2, hP12ne, rfl, hch12, hhead12 ▸ hs, hlast12 ▸ hg⟩
  have hnoS : ∀ (i : ℕ) (hi : i < P.length), 0 < i → ¬Start P[i] := by
    intro i hi hi0 hsi
    let P' := P.drop i
    have hP'len : P'.length = P.length - i := List.length_drop
    have hP'ne : P' ≠ [] := by intro h; simp [h] at hP'len; omega
    have hhd : P'.head hP'ne = P[i] := by rw [List.head_eq_getElem_zero hP'ne]; simp [P']
    have hls : P'.getLast hP'ne = P.getLast hP := by
      rw [List.getLast_eq_getElem hP'ne, List.getLast_eq_getElem hP]
      simp only [hP'len, P', List.getElem_drop]; congr 1; omega
    exact hmin P'.length (by omega) ⟨P', hP'ne, rfl, hch.suffix (List.drop_suffix i P), hhd ▸ hsi, hls ▸ hg⟩
  have hnoG : ∀ (i : ℕ) (hi : i < P.length), i + 1 < P.length → ¬Goal P[i] := by
    intro i hi hilt hgi
    let P' := P.take (i + 1)
    have hP'len : P'.length = i + 1 := by simp [P']; omega
    have hP'ne : P' ≠ [] := by intro h; simp [h] at hP'len
    have hhd : P'.head hP'ne = P.head hP := by
      rw [List.head_eq_getElem_zero hP'ne, List.head_eq_getElem_zero hP]; simp [P']
    have hls : P'.getLast hP'ne = P[i] := by
      rw [List.getLast_eq_getElem hP'ne]
      simp only [hP'len, P', List.getElem_take, Nat.add_sub_cancel]
    exact hmin P'.length (by omega) ⟨P', hP'ne, rfl, hch.prefix (List.take_prefix (i + 1) P), hhd ▸ hs, hls ▸ hgi⟩
  have hnoShort : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 1 < j → ¬R P[i] P[j] := by
    intro i j hi hj hij hR
    let P1 := P.take (i + 1)
    let P2 := P.drop j
    have hP1len : P1.length = i + 1 := by simp [P1]; omega
    have hP2len : P2.length = P.length - j := List.length_drop
    have hP1ne : P1 ≠ [] := by intro h; simp [h] at hP1len
    have hP2ne : P2 ≠ [] := by intro h; simp [h] at hP2len; omega
    have hP12ne : P1 ++ P2 ≠ [] := List.append_ne_nil_of_left_ne_nil hP1ne P2
    have hch12 : (P1 ++ P2).IsChain R := by
      rw [List.isChain_append]
      refine ⟨hch.prefix (List.take_prefix (i + 1) P), hch.suffix (List.drop_suffix j P), fun x hx y hy => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hP1ne] at hx
      rw [Option.mem_def, List.head?_eq_some_head hP2ne] at hy
      have hxEq : x = P[i]'hi := by
        rw [← Option.some.inj hx, List.getLast_eq_getElem hP1ne]
        simp only [hP1len, P1, List.getElem_take, Nat.add_sub_cancel]
      have hyEq : y = P[j]'hj := by
        rw [← Option.some.inj hy, List.head_eq_getElem_zero hP2ne]
        simp only [P2, List.getElem_drop, Nat.add_zero]
      rwa [hxEq, hyEq]
    have hhead12 : (P1 ++ P2).head hP12ne = P.head hP := by
      rw [List.head_append_of_ne_nil hP1ne, List.head_eq_getElem_zero hP1ne, List.head_eq_getElem_zero hP]
      simp [P1]
    have hlast12 : (P1 ++ P2).getLast hP12ne = P.getLast hP := by
      rw [List.getLast_append_of_ne_nil _ hP2ne, List.getLast_eq_getElem hP2ne, List.getLast_eq_getElem hP]
      simp only [hP2len, P2, List.getElem_drop]; congr 1; omega
    exact hmin _ (by simp [hP1len, hP2len]; omega) ⟨P1 ++ P2, hP12ne, rfl, hch12, hhead12 ▸ hs, hlast12 ▸ hg⟩
  exact ⟨P, hP, hnd, hch, hs, hg, hnoS, hnoG, hnoShort⟩

/-- **Triangular Forest Exchange**: simultaneously swapping `bs` out and `as` into a forest `F`
preserves being a forest whenever `(a_i, b_i)` is a valid swap and no forward swap `(a_i, b_j)`
(`i < j`) is valid. -/
private lemma cf_triangular_forest_exchange {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) :
    ∀ (m : ℕ) (F : Finset E) (as bs : List E),
      M.IsForest F → (has : as.length = m) → (hbs : bs.length = m) →
      as.Nodup → bs.Nodup →
      (∀ a ∈ as, a ∉ F) → (∀ b ∈ bs, b ∈ F) →
      (∀ (i : ℕ) (hi : i < m), M.IsForest (insert (as[i]'(by omega)) (F.erase (bs[i]'(by omega))))) →
      (∀ (i j : ℕ) (hi : i < m) (hj : j < m), i < j →
        ¬M.IsForest (insert (as[i]'(by omega)) (F.erase (bs[j]'(by omega))))) →
      M.IsForest ((F \ bs.toFinset) ∪ as.toFinset) := by
  intro m
  induction m with
  | zero =>
    intro F as bs hF has hbs _ _ _ _ _ _
    have ha0 : as = [] := List.eq_nil_of_length_eq_zero has
    have hb0 : bs = [] := List.eq_nil_of_length_eq_zero hbs
    subst ha0; subst hb0
    simpa using hF
  | succ m ih =>
    intro F as bs hF has hbs hndA hndB ha_out hb_in hdiag hno_fwd
    rcases as with _ | ⟨a₀, as'⟩
    · simp at has
    rcases bs with _ | ⟨b₀, bs'⟩
    · simp at hbs
    have has' : as'.length = m := by simpa using has
    have hbs' : bs'.length = m := by simpa using hbs
    rw [List.nodup_cons] at hndA hndB
    have hF1 : M.IsForest (insert a₀ (F.erase b₀)) := by
      simpa using hdiag 0 (Nat.zero_lt_succ m)
    set F₁ := insert a₀ (F.erase b₀)
    have ha'_out : ∀ a ∈ as', a ∉ F₁ := by
      intro a ha hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact hndA.1 ha
      · exact ha_out a (List.mem_cons_of_mem a₀ ha) (Finset.mem_of_mem_erase hmem')
    have hb'_in : ∀ b ∈ bs', b ∈ F₁ := by
      intro b hb
      have hbne : b ≠ b₀ := fun h => hndB.1 (h ▸ hb)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbne, hb_in b (List.mem_cons_of_mem b₀ hb)⟩)
    -- For every `j, k < m`, `M.IsForest (insert as'[j] (F₁.erase bs'[k])) ↔ M.IsForest (insert as'[j] (F.erase bs'[k]))`!
    have hswap_iff : ∀ (j k : ℕ) (hj : j < m) (hk : k < m),
        M.IsForest (insert (as'[j]'(by omega)) (F₁.erase (bs'[k]'(by omega)))) ↔
        M.IsForest (insert (as'[j]'(by omega)) (F.erase (bs'[k]'(by omega)))) := by
      intro j k hj hk
      set aj := as'[j]'(by omega)
      set bk := bs'[k]'(by omega)
      have hbk_ne : bk ≠ b₀ := fun h => hndB.1 (h ▸ List.getElem_mem _)
      have hbk_ne_a0 : bk ≠ a₀ := fun h =>
        ha_out a₀ (List.mem_cons_self ..) (h ▸ hb_in bk (List.mem_cons_of_mem b₀ (List.getElem_mem _)))
      have hH_F : M.IsForest (F.erase bk) := M.isForest_mono (Finset.erase_subset bk F) hF
      have ha0_notH : a₀ ∉ F.erase bk := fun h => ha_out a₀ (List.mem_cons_self ..) (Finset.mem_of_mem_erase h)
      have hb0_H : b₀ ∈ F.erase bk := Finset.mem_erase.mpr ⟨hbk_ne.symm, hb_in b₀ (List.mem_cons_self ..)⟩
      have hno0k : ¬M.IsForest (insert a₀ (F.erase bk)) := by
        simpa [bk] using hno_fwd 0 (k + 1) (Nat.zero_lt_succ m) (by omega) (Nat.zero_lt_succ k)
      have hreach_H : (M.toSimpleGraph (F.erase bk)).Reachable (M.end₁ a₀) (M.end₂ a₀) := by
        by_contra hnr
        exact hno0k ((M.isForest_insert_iff hH_F ha0_notH).mpr hnr)
      have hF_er_eq : F₁.erase bk = insert a₀ ((F.erase bk).erase b₀) := by
        ext x
        simp only [F₁, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxbk, rfl | ⟨hxb0, hxF⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxb0, hxbk, hxF⟩
        · rintro (rfl | ⟨hxb0, hxbk, hxF⟩)
          · exact ⟨hbk_ne_a0.symm, Or.inl rfl⟩
          · exact ⟨hxbk, Or.inr ⟨hxb0, hxF⟩⟩
      have hsub_F1 : insert a₀ ((F.erase bk).erase b₀) ⊆ F₁ := by
        rw [← hF_er_eq]; exact Finset.erase_subset bk F₁
      have hF_swap : M.IsForest (insert a₀ ((F.erase bk).erase b₀)) := M.isForest_mono hsub_F1 hF1
      have hnr_H' : ¬(M.toSimpleGraph ((F.erase bk).erase b₀)).Reachable (M.end₁ a₀) (M.end₂ a₀) :=
        (M.isForest_insert_iff (M.isForest_mono (Finset.erase_subset _ _) hH_F)
          (fun h => ha0_notH (Finset.mem_of_mem_erase h))).mp hF_swap
      have hreach_eq := M.reachable_swap_iff hH_F hb0_H ha0_notH hreach_H hnr_H' (M.end₁ aj) (M.end₂ aj)
      have haj_notH : aj ∉ F.erase bk := fun h =>
        ha_out aj (List.mem_cons_of_mem a₀ (List.getElem_mem _)) (Finset.mem_of_mem_erase h)
      have haj_notF1 : aj ∉ F₁.erase bk := fun h =>
        ha'_out aj (List.getElem_mem _) (Finset.mem_of_mem_erase h)
      rw [M.isForest_insert_iff (M.isForest_mono (Finset.erase_subset _ _) hF1) haj_notF1,
        M.isForest_insert_iff hH_F haj_notH, hF_er_eq, hreach_eq]
    have hrec := ih F₁ as' bs' hF1 has' hbs' hndA.2 hndB.2 ha'_out hb'_in
      (fun j hj => (hswap_iff j j hj hj).mpr (by simpa using hdiag (j + 1) (by omega)))
      (fun j k hj hk hjk => mt (hswap_iff j k hj hk).mp (by simpa using hno_fwd (j + 1) (k + 1) (by omega) (by omega) (by omega)))
    have hset_eq : (F₁ \ bs'.toFinset) ∪ as'.toFinset = (F \ (b₀ :: bs').toFinset) ∪ (a₀ :: as').toFinset := by
      ext x
      simp only [F₁, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        List.toFinset_cons]
      by_cases hxa0 : x = a₀
      · subst hxa0
        have ha0_not_bs' : x ∉ bs'.toFinset := fun h =>
          ha_out x (List.mem_cons_self ..) (hb_in x (List.mem_cons_of_mem b₀ (List.mem_toFinset.mp h)))
        simp [ha0_not_bs']
      · by_cases hxb0 : x = b₀
        · subst hxb0
          have hb0_not_as' : x ∉ as'.toFinset := fun h =>
            ha_out x (List.mem_cons_of_mem a₀ (List.mem_toFinset.mp h)) (hb_in x (List.mem_cons_self ..))
          simp [hxa0, hb0_not_as']
        · simp [hxa0, hxb0]
    rwa [hset_eq] at hrec

/-- Helper for Nash-Williams–Tutte Direction 1: every edge `y` on a simple path in forest `F`
between `end₁ e` and `end₂ e` can be swapped out for `e`. -/
private lemma MGraph.isForest_swap_of_path_edge {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {F : Finset E} (hF : M.IsForest F) {e y : E}
    (he : e ∉ F) (hy : y ∈ F)
    (p : (M.toSimpleGraph F).Walk (M.end₁ e) (M.end₂ e)) (hp : p.IsPath)
    (hmem : s(M.end₁ y, M.end₂ y) ∈ p.edges) :
    M.IsForest (insert e (F.erase y)) := by
  have hFer : M.IsForest (F.erase y) := M.isForest_mono (Finset.erase_subset y F) hF
  rw [M.isForest_insert_iff hFer (fun h => he (Finset.mem_of_mem_erase h))]
  intro hreach_e
  have hG'_le : ∀ {a b : V},
      ((M.toSimpleGraph F).Adj a b ∧ s(a, b) ≠ s(M.end₁ y, M.end₂ y)) →
      (M.toSimpleGraph (F.erase y)).Adj a b := by
    rintro a b ⟨⟨e', he'F, hend⟩, hne⟩
    refine ⟨e', Finset.mem_erase.mpr ⟨fun heq => hne ?_, he'F⟩, hend⟩
    subst heq
    rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  have hmono : ∀ {a b : V},
      ({ Adj := fun p q => (M.toSimpleGraph F).Adj p q ∧ s(p, q) ≠ s(M.end₁ y, M.end₂ y)
         symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
         loopless := ⟨fun _ h => (M.toSimpleGraph F).loopless.irrefl _ h.1⟩ } : SimpleGraph V).Reachable a b →
      (M.toSimpleGraph (F.erase y)).Reachable a b := fun hr => hr.mono (fun _ _ h => hG'_le h)
  have hreach_y : (M.toSimpleGraph (F.erase y)).Reachable (M.end₁ y) (M.end₂ y) := by
    rcases cf_walk_split_at_edge p hp.isTrail.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ((hmono h1).symm.trans hreach_e).trans (hmono h2).symm
    · exact ((hmono h2).trans hreach_e.symm).trans (hmono h1)
  have hFy : M.IsForest (insert y (F.erase y)) := by rwa [Finset.insert_erase hy]
  exact ((M.isForest_insert_iff hFer (Finset.notMem_erase y F)).mp hFy) hreach_y

/-- **Nash-Williams–Tutte 2-Spanning-Tree Packing Theorem**:
A finite nonempty loopless multigraph `M` contains 2 edge-disjoint spanning trees if (and only if)
every vertex coloring `φ : V → V` has `2 * ((univ.image φ).card - 1) ≤ M.crossCount φ`. -/
private lemma cf_exists_two_spanningTrees {V E : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    (M : MGraph V E)
    (hpart : ∀ φ : V → V, 2 * ((Finset.univ.image φ).card - 1) ≤ M.crossCount φ) :
    ∃ T₁ T₂ : Finset E,
      M.IsForest T₁ ∧ (M.toSimpleGraph T₁).Connected ∧
      M.IsForest T₂ ∧ (M.toSimpleGraph T₂).Connected ∧
      Disjoint T₁ T₂ := by
  classical
  let Pairs : Finset (Finset E × Finset E) :=
    Finset.univ.filter fun p => M.IsForest p.1 ∧ M.IsForest p.2 ∧ Disjoint p.1 p.2
  have hPairs_ne : Pairs.Nonempty :=
    ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.isForest_empty, M.isForest_empty, Finset.disjoint_empty_left ∅⟩⟩
  obtain ⟨⟨F₀, F₁⟩, hmem_max, hmax⟩ := Finset.exists_max_image Pairs (fun p => p.1.card + p.2.card) hPairs_ne
  obtain ⟨hF₀, hF₁, hdisj⟩ := (Finset.mem_filter.mp hmem_max).2
  dsimp only at hmax hF₀ hF₁ hdisj
  have hle₀ : F₀.card ≤ Fintype.card V - 1 := M.forest_card_le hF₀
  have hle₁ : F₁.card ≤ Fintype.card V - 1 := M.forest_card_le hF₁
  have hsum_eq : F₀.card + F₁.card = 2 * (Fintype.card V - 1) := by
    by_contra hne
    have hlt : F₀.card + F₁.card < 2 * (Fintype.card V - 1) := by omega
    -- Define the exchange digraph `Arc`, sources `Src`, targets `Tgt`.
    let Arc : E → E → Prop := fun x y =>
      (y ∈ F₀ ∧ x ∉ F₀ ∧ M.IsForest (insert x (F₀.erase y))) ∨
      (y ∈ F₁ ∧ x ∉ F₁ ∧ M.IsForest (insert x (F₁.erase y)))
    let Src : E → Prop := fun x => x ∉ F₀ ∧ x ∉ F₁
    let Tgt : E → Prop := fun x =>
      (x ∉ F₀ ∧ M.IsForest (insert x F₀)) ∨ (x ∉ F₁ ∧ M.IsForest (insert x F₁))
    by_cases hEx : ∃ (P : List E) (hP : P ≠ []), P.IsChain Arc ∧ Src (P.head hP) ∧ Tgt (P.getLast hP)
    · -- Direction 2: augment `(F₀, F₁)` along a shortest chain `P`!
      obtain ⟨P, hPne, hPnd, hPch, hPsrc, hPtgt, hPnoS, hPnoT, hPnoSh⟩ := cf_exists_min_chain Arc Src Tgt hEx
      by_cases hlen1 : P.length = 1
      · have heq : P.head hPne = P.getLast hPne := by
          rw [List.head_eq_getElem_zero hPne, List.getLast_eq_getElem hPne]; congr 1; omega
        set e₀ := P.head hPne
        have htgt0 : Tgt e₀ := heq ▸ hPtgt
        rcases htgt0 with ⟨_, hF0'⟩ | ⟨_, hF1'⟩
        · have hmem' : (insert e₀ F₀, F₁) ∈ Pairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF0', hF₁, Finset.disjoint_insert_left.mpr ⟨hPsrc.2, hdisj⟩⟩
          have hle := hmax _ hmem'
          dsimp only at hle
          rw [Finset.card_insert_of_notMem hPsrc.1] at hle; omega
        · have hmem' : (F₀, insert e₀ F₁) ∈ Pairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀, hF1', Finset.disjoint_insert_right.mpr ⟨hPsrc.1, hdisj⟩⟩
          have hle := hmax _ hmem'
          dsimp only at hle
          rw [Finset.card_insert_of_notMem hPsrc.2] at hle; omega
      · have hlen2 : 2 ≤ P.length := by have := List.length_pos_of_ne_nil hPne; omega
        -- Prove augmentation given a forest pair `(A, B)` with `P[1] ∈ A` (symmetric in `F₀, F₁`!).
        have haug : ∀ (A B : Finset E),
            M.IsForest A → M.IsForest B → Disjoint A B →
            A.card + B.card = F₀.card + F₁.card →
            (∀ x y, Arc x y ↔ (y ∈ A ∧ x ∉ A ∧ M.IsForest (insert x (A.erase y))) ∨
              (y ∈ B ∧ x ∉ B ∧ M.IsForest (insert x (B.erase y)))) →
            (∀ x, Src x ↔ x ∉ A ∧ x ∉ B) →
            (∀ x, Tgt x ↔ (x ∉ A ∧ M.IsForest (insert x A)) ∨ (x ∉ B ∧ M.IsForest (insert x B))) →
            P[1]'(by omega) ∈ A → False := by
          intro A B hFA hFB hAB hcardAB hArc_iff hSrc_iff hTgt_iff hP1A
          -- Every `P[k]` (`1 ≤ k < P.length`) alternates: odd `k` in `A`, even `k ≥ 2` in `B`!
          have halt : ∀ (k : ℕ) (hk : k < P.length),
              if k = 0 then P[k]'hk ∉ A ∧ P[k]'hk ∉ B
              else if k % 2 = 1 then P[k]'hk ∈ A ∧ P[k]'hk ∉ B
              else P[k]'hk ∈ B ∧ P[k]'hk ∉ A := by
            intro k
            induction k with
            | zero =>
              intro hk
              simp only [↓reduceIte]
              rw [← hSrc_iff]
              simpa [List.head_eq_getElem_zero hPne] using hPsrc
            | succ k ih =>
              intro hk
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              have hstep := (hArc_iff _ _).mp (List.isChain_iff_getElem.mp hPch k hk)
              by_cases hk0 : k = 0
              · subst hk0
                simp only [Nat.zero_add, Nat.one_mod, ↓reduceIte]
                exact ⟨hP1A, Finset.disjoint_left.mp hAB hP1A⟩
              · have hprev := ih (by omega)
                simp only [hk0, ↓reduceIte] at hprev
                by_cases hodd : k % 2 = 1
                · simp only [hodd, ↓reduceIte] at hprev
                  have heven : (k + 1) % 2 ≠ 1 := by omega
                  simp only [heven, ↓reduceIte]
                  rcases hstep with ⟨_, hk_notA, _⟩ | ⟨hk1B, _, _⟩
                  · exact (hk_notA hprev.1).elim
                  · exact ⟨hk1B, Finset.disjoint_right.mp hAB hk1B⟩
                · simp only [hodd, ↓reduceIte] at hprev
                  have hodd1 : (k + 1) % 2 = 1 := by omega
                  simp only [hodd1, ↓reduceIte]
                  rcases hstep with ⟨hk1A, _, _⟩ | ⟨_, hk_notB, _⟩
                  · exact ⟨hk1A, Finset.disjoint_left.mp hAB hk1A⟩
                  · exact (hk_notB hprev.1).elim
          -- Extract even/odd indexed elements of `P`.
          let evens (n : ℕ) : List E := (List.range n).filterMap fun i =>
            if hi : 2 * i < P.length then some (P[2 * i]'hi) else none
          let odds (n : ℕ) : List E := (List.range n).filterMap fun i =>
            if hi : 2 * i + 1 < P.length then some (P[2 * i + 1]'hi) else none
          -- Better: build `addA, remA, addB, remB` directly via `List.ofFn`!
          set r := P.length - 1
          have hr1 : 1 ≤ r := by omega
          have hP_inj : ∀ {i j : ℕ} (hi : i < P.length) (hj : j < P.length), P[i]'hi = P[j]'hj → i = j := by
            intro i j hi hj heq
            exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hPnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
          have hswap_even : ∀ (k : ℕ) (hk : 2 * k + 1 < P.length),
              M.IsForest (insert (P[2 * k]'(by omega)) (A.erase (P[2 * k + 1]'hk))) := by
            intro k hk
            have hstep := (hArc_iff _ _).mp (List.isChain_iff_getElem.mp hPch (2 * k) hk)
            have h1 := halt (2 * k + 1) hk
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              show (2 * k + 1) % 2 = 1 by omega] at h1
            rcases hstep with ⟨_, _, hF⟩ | ⟨hB, _, _⟩
            · exact hF
            · exact (h1.2 hB).elim
          have hswap_odd : ∀ (k : ℕ) (hk : 2 * k + 2 < P.length),
              M.IsForest (insert (P[2 * k + 1]'(by omega)) (B.erase (P[2 * k + 2]'hk))) := by
            intro k hk
            have hstep := (hArc_iff _ _).mp (List.isChain_iff_getElem.mp hPch (2 * k + 1) hk)
            have h1 := halt (2 * k + 2) hk
            simp only [show 2 * k + 2 ≠ 0 by omega, ↓reduceIte,
              show (2 * k + 2) % 2 ≠ 1 by omega] at h1
            rcases hstep with ⟨hA, _, _⟩ | ⟨_, _, hF⟩
            · exact (h1.2 hA).elim
            · exact hF
          have hno_fwd_A : ∀ (i j : ℕ) (hi : 2 * i < P.length) (hj : 2 * j + 1 < P.length), i < j →
              ¬M.IsForest (insert (P[2 * i]'hi) (A.erase (P[2 * j + 1]'hj))) := by
            intro i j hi hj hij hF
            have h1 := halt (2 * i) hi
            have h2 := halt (2 * j + 1) hj
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              show (2 * j + 1) % 2 = 1 by omega] at h2
            have hi_notA : P[2 * i]'hi ∉ A := by
              by_cases hi0 : 2 * i = 0
              · simp only [hi0, ↓reduceIte] at h1 ⊢; exact h1.1
              · simp only [hi0, ↓reduceIte, show (2 * i) % 2 ≠ 1 by omega] at h1; exact h1.2
            exact hPnoSh (2 * i) (2 * j + 1) hi hj (by omega)
              ((hArc_iff _ _).mpr (Or.inl ⟨h2.1, hi_notA, hF⟩))
          have hno_fwd_B : ∀ (i j : ℕ) (hi : 2 * i + 1 < P.length) (hj : 2 * j + 2 < P.length), i < j →
              ¬M.IsForest (insert (P[2 * i + 1]'hi) (B.erase (P[2 * j + 2]'hj))) := by
            intro i j hi hj hij hF
            have h1 := halt (2 * i + 1) hi
            have h2 := halt (2 * j + 2) hj
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              show (2 * i + 1) % 2 = 1 by omega] at h1
            simp only [show 2 * j + 2 ≠ 0 by omega, ↓reduceIte,
              show (2 * j + 2) % 2 ≠ 1 by omega] at h2
            exact hPnoSh (2 * i + 1) (2 * j + 2) hi hj (by omega)
              ((hArc_iff _ _).mpr (Or.inr ⟨h2.1, h1.2, hF⟩))
          -- General helper: inserting an unpaired target `er` into a forest `F` preserves triangular exchange.
          have htri_plus : ∀ (F : Finset E) (er : E) (m : ℕ) (as bs : List E),
              M.IsForest F → er ∉ F → M.IsForest (insert er F) →
              (has : as.length = m) → (hbs : bs.length = m) → as.Nodup → bs.Nodup →
              (∀ a ∈ as, a ∉ F ∧ a ≠ er ∧ ¬M.IsForest (insert a F)) →
              (∀ b ∈ bs, b ∈ F) →
              (∀ (i : ℕ) (hi : i < m), M.IsForest (insert (as[i]'(by omega)) (F.erase (bs[i]'(by omega))))) →
              (∀ (i j : ℕ) (hi : i < m) (hj : j < m), i < j →
                ¬M.IsForest (insert (as[i]'(by omega)) (F.erase (bs[j]'(by omega))))) →
              M.IsForest ((insert er F \ bs.toFinset) ∪ as.toFinset) := by
            intro F er m as bs hFF her_not hFer has hbs hndA hndB ha_prop hb_in hdiag hnofwd
            refine cf_triangular_forest_exchange M m (insert er F) as bs hFer has hbs hndA hndB
              (fun a ha hmem => by
                rcases Finset.mem_insert.mp hmem with rfl | hmem'
                · exact (ha_prop a ha).2.1 rfl
                · exact (ha_prop a ha).1 hmem')
              (fun b hb => Finset.mem_insert_of_mem (hb_in b hb))
              (fun i hi => ?_)
              (fun i j hi hj hij hF' => hnofwd i j hi hj hij
                (M.isForest_mono (by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                      ⟨(Finset.mem_erase.mp hx').1, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hx')⟩)) hF'))
            -- Prove `M.IsForest (insert as[i] ((insert er F).erase bs[i]))` via `reachable_swap_iff`!
            set ai := as[i]'(by omega)
            set bi := bs[i]'(by omega)
            have hbi_ne_er : bi ≠ er := fun h => her_not (h ▸ hb_in bi (List.getElem_mem _))
            have hai_notF : ai ∉ F := (ha_prop ai (List.getElem_mem _)).1
            have hbi_F : bi ∈ F := hb_in bi (List.getElem_mem _)
            have hFswap : M.IsForest (insert ai (F.erase bi)) := hdiag i hi
            have hreach_ai : (M.toSimpleGraph F).Reachable (M.end₁ ai) (M.end₂ ai) := by
              by_contra hnr
              exact (ha_prop ai (List.getElem_mem _)).2.2 ((M.isForest_insert_iff hFF hai_notF).mpr hnr)
            have hnr_ai : ¬(M.toSimpleGraph (F.erase bi)).Reachable (M.end₁ ai) (M.end₂ ai) :=
              (M.isForest_insert_iff (M.isForest_mono (Finset.erase_subset _ _) hFF)
                (fun h => hai_notF (Finset.mem_of_mem_erase h))).mp hFswap
            have hnr_er : ¬(M.toSimpleGraph F).Reachable (M.end₁ er) (M.end₂ er) :=
              (M.isForest_insert_iff hFF her_not).mp hFer
            have hnr_er' : ¬(M.toSimpleGraph (insert ai (F.erase bi))).Reachable (M.end₁ er) (M.end₂ er) := by
              rw [M.reachable_swap_iff hFF hbi_F hai_notF hreach_ai hnr_ai]; exact hnr_er
            have her_not_swap : er ∉ insert ai (F.erase bi) := by
              intro h; rcases Finset.mem_insert.mp h with heq | h'
              · exact (ha_prop ai (List.getElem_mem _)).2.1 heq.symm
              · exact her_not (Finset.mem_of_mem_erase h')
            have hFins : M.IsForest (insert er (insert ai (F.erase bi))) :=
              (M.isForest_insert_iff hFswap her_not_swap).mpr hnr_er'
            have hset : insert er (insert ai (F.erase bi)) = insert ai ((insert er F).erase bi) := by
              ext x; simp only [Finset.mem_insert, Finset.mem_erase]
              by_cases hx : x = er
              · subst hx; simp [hbi_ne_er.symm]
              · simp [hx]
            rwa [hset] at hFins
          -- Split on parity of `r = P.length - 1`!
          have hlast_eq : P.getLast hPne = P[r]'(by omega) := List.getLast_eq_getElem hPne
          have htgt_r : Tgt (P[r]'(by omega)) := hlast_eq ▸ hPtgt
          rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
          · -- `r = 2 * t` (`t ≥ 1`), so `P[r] ∈ B` and `M.IsForest (insert P[r] A)`!
            have ht1 : 1 ≤ t := by omega
            have hPr_alt := halt r (by omega)
            simp only [show r ≠ 0 by omega, ↓reduceIte, show r % 2 ≠ 1 by omega] at hPr_alt
            have hPr_forA : M.IsForest (insert (P[r]'(by omega)) A) := by
              rcases (hTgt_iff _).mp htgt_r with ⟨_, hF⟩ | ⟨hnotB, _⟩
              · exact hF
              · exact (hnotB hPr_alt.1).elim
            let asA : List E := List.ofFn fun i : Fin t => P[2 * i.1]'(by omega)
            let bsA : List E := List.ofFn fun i : Fin t => P[2 * i.1 + 1]'(by omega)
            let asB : List E := List.ofFn fun i : Fin t => P[2 * i.1 + 1]'(by omega)
            let bsB : List E := List.ofFn fun i : Fin t => P[2 * i.1 + 2]'(by omega)
            have hA'F : M.IsForest ((insert (P[r]'(by omega)) A \ bsA.toFinset) ∪ asA.toFinset) := by
              refine htri_plus A (P[r]'(by omega)) t asA bsA hFA hPr_alt.2 hPr_forA
                (by simp [asA]) (by simp [bsA])
                (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))
                (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))
                ?_ ?_ (fun i hi => by
                  simp only [asA, bsA, List.getElem_ofFn]; exact hswap_even i (by omega))
                (fun i j hi hj hij => by
                  simp only [asA, bsA, List.getElem_ofFn]; exact hno_fwd_A i j (by omega) (by omega) hij)
              · intro a ha
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
                have hi_alt := halt (2 * i.1) (by omega)
                have hnotA : P[2 * i.1]'(by omega) ∉ A := by
                  by_cases hi0 : 2 * i.1 = 0
                  · simp only [hi0, ↓reduceIte] at hi_alt ⊢; exact hi_alt.1
                  · simp only [hi0, ↓reduceIte, show (2 * i.1) % 2 ≠ 1 by omega] at hi_alt; exact hi_alt.2
                refine ⟨hnotA, fun heq => by have := hP_inj _ _ heq; omega, fun hF => ?_⟩
                exact hPnoT (2 * i.1) (by omega) (by omega) ((hTgt_iff _).mpr (Or.inl ⟨hnotA, hF⟩))
              · intro b hb
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
                have hi_alt := halt (2 * i.1 + 1) (by omega)
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  show (2 * i.1 + 1) % 2 = 1 by omega] at hi_alt
                exact hi_alt.1
            have hB'F : M.IsForest ((B \ bsB.toFinset) ∪ asB.toFinset) := by
              refine cf_triangular_forest_exchange M t B asB bsB hFB
                (by simp [asB]) (by simp [bsB])
                (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))
                (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))
                ?_ ?_ (fun i hi => by simpa [asB, bsB] using hswap_odd i (by omega))
                (fun i j hi hj hij => by simpa [asB, bsB] using hno_fwd_B i j (by omega) (by omega) hij)
              · intro a ha
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
                have hi_alt := halt (2 * i.1 + 1) (by omega)
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  show (2 * i.1 + 1) % 2 = 1 by omega] at hi_alt
                exact hi_alt.2
              · intro b hb
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
                have hi_alt := halt (2 * i.1 + 2) (by omega)
                simp only [show 2 * i.1 + 2 ≠ 0 by omega, ↓reduceIte,
                  show (2 * i.1 + 2) % 2 ≠ 1 by omega] at hi_alt
                exact hi_alt.1
            set A' := (insert (P[r]'(by omega)) A \ bsA.toFinset) ∪ asA.toFinset
            set B' := (B \ bsB.toFinset) ∪ asB.toFinset
            have hdisj' : Disjoint A' B' := by
              refine Finset.disjoint_left.mpr fun x hxA hxB => ?_
              have hmem_asA : x ∈ asA.toFinset → ∃ i : Fin t, P[2 * i.1]'(by omega) = x := by
                intro h; exact List.mem_ofFn.mp (List.mem_toFinset.mp h)
              have hmem_bsA : ∀ i : Fin t, P[2 * i.1 + 1]'(by omega) ∈ bsA.toFinset := fun i =>
                List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
              have hmem_asB : x ∈ asB.toFinset → ∃ i : Fin t, P[2 * i.1 + 1]'(by omega) = x := by
                intro h; exact List.mem_ofFn.mp (List.mem_toFinset.mp h)
              have hmem_bsB : ∀ i : Fin t, P[2 * i.1 + 2]'(by omega) ∈ bsB.toFinset := fun i =>
                List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
              rcases Finset.mem_union.mp hxA with hxA1 | hxA2 <;> rcases Finset.mem_union.mp hxB with hxB1 | hxB2
              · obtain ⟨hxA1', _⟩ := Finset.mem_sdiff.mp hxA1
                obtain ⟨hxB1', hnot_bsB⟩ := Finset.mem_sdiff.mp hxB1
                rcases Finset.mem_insert.mp hxA1' with rfl | hxA0
                · have hr_mem : P[r]'(by omega) ∈ bsB.toFinset := by
                    have h := hmem_bsB ⟨t - 1, by omega⟩
                    have heq : 2 * (t - 1) + 2 = r := by omega
                    simpa [heq] using h
                  exact hnot_bsB hr_mem
                · exact Finset.disjoint_left.mp hAB hxA0 hxB1'
              · obtain ⟨_, hnot_bsA⟩ := Finset.mem_sdiff.mp hxA1
                obtain ⟨i, rfl⟩ := hmem_asB hxB2
                exact hnot_bsA (hmem_bsA i)
              · obtain ⟨i, rfl⟩ := hmem_asA hxA2
                obtain ⟨hxB1', hnot_bsB⟩ := Finset.mem_sdiff.mp hxB1
                by_cases hi0 : i.1 = 0
                · have h0 := halt 0 (by omega)
                  simp only [↓reduceIte] at h0
                  have : P[2 * i.1]'(by omega) = P[0]'(by omega) := by congr 1; omega
                  exact h0.2 (this ▸ hxB1')
                · have hmem : P[2 * i.1]'(by omega) ∈ bsB.toFinset := by
                    have h := hmem_bsB ⟨i.1 - 1, by omega⟩
                    have heq : 2 * (i.1 - 1) + 2 = 2 * i.1 := by omega
                    simpa [heq] using h
                  exact hnot_bsB hmem
              · obtain ⟨i, hi⟩ := hmem_asA hxA2
                obtain ⟨j, hj⟩ := hmem_asB hxB2
                have := hP_inj _ _ (hi.trans hj.symm); omega
            have hA'card : A'.card = A.card + 1 := by
              have hdisj_u : Disjoint (insert (P[r]'(by omega)) A \ bsA.toFinset) asA.toFinset := by
                refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h2)
                rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp h1).1 with heq | hxA
                · have := hP_inj _ _ heq; omega
                · have hi_alt := halt (2 * i.1) (by omega)
                  by_cases hi0 : 2 * i.1 = 0
                  · simp only [hi0, ↓reduceIte] at hi_alt hxA; exact hi_alt.1 hxA
                  · simp only [hi0, ↓reduceIte, show (2 * i.1) % 2 ≠ 1 by omega] at hi_alt; exact hi_alt.2 hxA
              have hsub_bsA : bsA.toFinset ⊆ insert (P[r]'(by omega)) A := by
                intro b hb
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hb)
                have hi_alt := halt (2 * i.1 + 1) (by omega)
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  show (2 * i.1 + 1) % 2 = 1 by omega] at hi_alt
                exact Finset.mem_insert_of_mem hi_alt.1
              have hcard_asA : asA.toFinset.card = t := by
                rw [List.toFinset_card_of_nodup (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))]
                simp
              have hcard_bsA : bsA.toFinset.card = t := by
                rw [List.toFinset_card_of_nodup (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))]
                simp
              have hcard_ins : (insert (P[r]'(by omega)) A).card = A.card + 1 := Finset.card_insert_of_notMem hPr_alt.2
              have hle_bsA : bsA.toFinset.card ≤ (insert (P[r]'(by omega)) A).card := Finset.card_le_card hsub_bsA
              rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_sdiff_of_subset hsub_bsA,
                hcard_ins, hcard_asA, hcard_bsA]
              omega
            have hB'card : B'.card = B.card := by
              have hdisj_u : Disjoint (B \ bsB.toFinset) asB.toFinset := by
                refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h2)
                have hi_alt := halt (2 * i.1 + 1) (by omega)
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  show (2 * i.1 + 1) % 2 = 1 by omega] at hi_alt
                exact hi_alt.2 (Finset.mem_sdiff.mp h1).1
              have hsub_bsB : bsB.toFinset ⊆ B := by
                intro b hb
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hb)
                have hi_alt := halt (2 * i.1 + 2) (by omega)
                simp only [show 2 * i.1 + 2 ≠ 0 by omega, ↓reduceIte,
                  show (2 * i.1 + 2) % 2 ≠ 1 by omega] at hi_alt
                exact hi_alt.1
              have hcard_asB : asB.toFinset.card = t := by
                rw [List.toFinset_card_of_nodup (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))]
                simp
              have hcard_bsB : bsB.toFinset.card = t := by
                rw [List.toFinset_card_of_nodup (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))]
                simp
              have hle_bsB : bsB.toFinset.card ≤ B.card := Finset.card_le_card hsub_bsB
              rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_sdiff_of_subset hsub_bsB, hcard_asB, hcard_bsB]
              omega
            have hmem' : (A', B') ∈ Pairs :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'F, hB'F, hdisj'⟩
            have hle := hmax _ hmem'
            dsimp only at hle; omega
          · -- `r = 2 * t + 1`, so `P[r] ∈ A` and `M.IsForest (insert P[r] B)`!
            have hPr_alt := halt r (by omega)
            simp only [show r ≠ 0 by omega, ↓reduceIte, show r % 2 = 1 by omega] at hPr_alt
            have hPr_forB : M.IsForest (insert (P[r]'(by omega)) B) := by
              rcases (hTgt_iff _).mp htgt_r with ⟨hnotA, _⟩ | ⟨_, hF⟩
              · exact (hnotA hPr_alt.1).elim
              · exact hF
            let asA : List E := List.ofFn fun i : Fin (t + 1) => P[2 * i.1]'(by omega)
            let bsA : List E := List.ofFn fun i : Fin (t + 1) => P[2 * i.1 + 1]'(by omega)
            let asB : List E := List.ofFn fun i : Fin t => P[2 * i.1 + 1]'(by omega)
            let bsB : List E := List.ofFn fun i : Fin t => P[2 * i.1 + 2]'(by omega)
            have hA'F : M.IsForest ((A \ bsA.toFinset) ∪ asA.toFinset) := by
              refine cf_triangular_forest_exchange M (t + 1) A asA bsA hFA
                (by simp [asA]) (by simp [bsA])
                (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))
                (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))
                ?_ ?_ (fun i hi => by
                  simp only [asA, bsA, List.getElem_ofFn]; exact hswap_even i (by omega))
                (fun i j hi hj hij => by
                  simp only [asA, bsA, List.getElem_ofFn]; exact hno_fwd_A i j (by omega) (by omega) hij)
              · intro a ha
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
                have hi_alt := halt (2 * i.1) (by omega)
                by_cases hi0 : 2 * i.1 = 0
                · simp only [hi0, ↓reduceIte] at hi_alt ⊢; exact hi_alt.1
                · simp only [hi0, ↓reduceIte, show (2 * i.1) % 2 ≠ 1 by omega] at hi_alt; exact hi_alt.2
              · intro b hb
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
                have hi_alt := halt (2 * i.1 + 1) (by omega)
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  show (2 * i.1 + 1) % 2 = 1 by omega] at hi_alt
                exact hi_alt.1
            have hB'F : M.IsForest ((insert (P[r]'(by omega)) B \ bsB.toFinset) ∪ asB.toFinset) := by
              refine htri_plus B (P[r]'(by omega)) t asB bsB hFB hPr_alt.2 hPr_forB
                (by simp [asB]) (by simp [bsB])
                (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))
                (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))
                ?_ ?_ (fun i hi => by simpa [asB, bsB] using hswap_odd i (by omega))
                (fun i j hi hj hij => by simpa [asB, bsB] using hno_fwd_B i j (by omega) (by omega) hij)
              · intro a ha
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
                have hi_alt := halt (2 * i.1 + 1) (by omega)
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  show (2 * i.1 + 1) % 2 = 1 by omega] at hi_alt
                refine ⟨hi_alt.2, fun heq => by have := hP_inj _ _ heq; omega, fun hF => ?_⟩
                exact hPnoT (2 * i.1 + 1) (by omega) (by omega) ((hTgt_iff _).mpr (Or.inr ⟨hi_alt.2, hF⟩))
              · intro b hb
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
                have hi_alt := halt (2 * i.1 + 2) (by omega)
                simp only [show 2 * i.1 + 2 ≠ 0 by omega, ↓reduceIte,
                  show (2 * i.1 + 2) % 2 ≠ 1 by omega] at hi_alt
                exact hi_alt.1
            set A' := (A \ bsA.toFinset) ∪ asA.toFinset
            set B' := (insert (P[r]'(by omega)) B \ bsB.toFinset) ∪ asB.toFinset
            have hdisj' : Disjoint A' B' := by
              refine Finset.disjoint_left.mpr fun x hxA hxB => ?_
              have hmem_asA : x ∈ asA.toFinset → ∃ i : Fin (t + 1), P[2 * i.1]'(by omega) = x := fun h =>
                List.mem_ofFn.mp (List.mem_toFinset.mp h)
              have hmem_bsA : ∀ i : Fin (t + 1), P[2 * i.1 + 1]'(by omega) ∈ bsA.toFinset := fun i =>
                List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
              have hmem_asB : x ∈ asB.toFinset → ∃ i : Fin t, P[2 * i.1 + 1]'(by omega) = x := fun h =>
                List.mem_ofFn.mp (List.mem_toFinset.mp h)
              have hmem_bsB : ∀ i : Fin t, P[2 * i.1 + 2]'(by omega) ∈ bsB.toFinset := fun i =>
                List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
              rcases Finset.mem_union.mp hxA with hxA1 | hxA2 <;> rcases Finset.mem_union.mp hxB with hxB1 | hxB2
              · obtain ⟨hxA1', hnot_bsA⟩ := Finset.mem_sdiff.mp hxA1
                obtain ⟨hxB1', _⟩ := Finset.mem_sdiff.mp hxB1
                rcases Finset.mem_insert.mp hxB1' with rfl | hxB0
                · have hr_mem : P[r]'(by omega) ∈ bsA.toFinset := by
                    have h := hmem_bsA ⟨t, by omega⟩
                    have heq : 2 * t + 1 = r := by omega
                    simpa [heq] using h
                  exact hnot_bsA hr_mem
                · exact Finset.disjoint_left.mp hAB hxA1' hxB0
              · obtain ⟨_, hnot_bsA⟩ := Finset.mem_sdiff.mp hxA1
                obtain ⟨i, rfl⟩ := hmem_asB hxB2
                exact hnot_bsA (hmem_bsA ⟨i.1, by omega⟩)
              · obtain ⟨i, rfl⟩ := hmem_asA hxA2
                obtain ⟨hxB1', hnot_bsB⟩ := Finset.mem_sdiff.mp hxB1
                rcases Finset.mem_insert.mp hxB1' with heq | hxB0
                · have := hP_inj _ _ heq; omega
                · by_cases hi0 : i.1 = 0
                  · have h0 := halt 0 (by omega)
                    simp only [↓reduceIte] at h0
                    have : P[2 * i.1]'(by omega) = P[0]'(by omega) := by congr 1; omega
                    exact h0.2 (this ▸ hxB0)
                  · have hmem : P[2 * i.1]'(by omega) ∈ bsB.toFinset := by
                      have h := hmem_bsB ⟨i.1 - 1, by omega⟩
                      have heq : 2 * (i.1 - 1) + 2 = 2 * i.1 := by omega
                      simpa [heq] using h
                    exact hnot_bsB hmem
              · obtain ⟨i, hi⟩ := hmem_asA hxA2
                obtain ⟨j, hj⟩ := hmem_asB hxB2
                have := hP_inj _ _ (hi.trans hj.symm); omega
            have hA'card : A'.card = A.card := by
              have hdisj_u : Disjoint (A \ bsA.toFinset) asA.toFinset := by
                refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h2)
                have hi_alt := halt (2 * i.1) (by omega)
                by_cases hi0 : 2 * i.1 = 0
                · have hxA := (Finset.mem_sdiff.mp h1).1
                  simp only [hi0, ↓reduceIte] at hi_alt hxA; exact hi_alt.1 hxA
                · simp only [hi0, ↓reduceIte, show (2 * i.1) % 2 ≠ 1 by omega] at hi_alt; exact hi_alt.2 (Finset.mem_sdiff.mp h1).1
              have hsub_bsA : bsA.toFinset ⊆ A := by
                intro b hb
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hb)
                have hi_alt := halt (2 * i.1 + 1) (by omega)
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  show (2 * i.1 + 1) % 2 = 1 by omega] at hi_alt
                exact hi_alt.1
              have hcard_asA : asA.toFinset.card = t + 1 := by
                rw [List.toFinset_card_of_nodup (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))]
                simp
              have hcard_bsA : bsA.toFinset.card = t + 1 := by
                rw [List.toFinset_card_of_nodup (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))]
                simp
              have hle_bsA : bsA.toFinset.card ≤ A.card := Finset.card_le_card hsub_bsA
              rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_sdiff_of_subset hsub_bsA, hcard_asA, hcard_bsA]
              omega
            have hB'card : B'.card = B.card + 1 := by
              have hdisj_u : Disjoint (insert (P[r]'(by omega)) B \ bsB.toFinset) asB.toFinset := by
                refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h2)
                rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp h1).1 with heq | hxB
                · have := hP_inj _ _ heq; omega
                · have hi_alt := halt (2 * i.1 + 1) (by omega)
                  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                    show (2 * i.1 + 1) % 2 = 1 by omega] at hi_alt
                  exact hi_alt.2 hxB
              have hsub_bsB : bsB.toFinset ⊆ insert (P[r]'(by omega)) B := by
                intro b hb
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hb)
                have hi_alt := halt (2 * i.1 + 2) (by omega)
                simp only [show 2 * i.1 + 2 ≠ 0 by omega, ↓reduceIte,
                  show (2 * i.1 + 2) % 2 ≠ 1 by omega] at hi_alt
                exact Finset.mem_insert_of_mem hi_alt.1
              have hcard_asB : asB.toFinset.card = t := by
                rw [List.toFinset_card_of_nodup (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))]
                simp
              have hcard_bsB : bsB.toFinset.card = t := by
                rw [List.toFinset_card_of_nodup (List.nodup_ofFn.mpr fun i j h => Fin.ext (by have := hP_inj _ _ h; omega))]
                simp
              have hcard_ins : (insert (P[r]'(by omega)) B).card = B.card + 1 := Finset.card_insert_of_notMem hPr_alt.2
              have hle_bsB : bsB.toFinset.card ≤ (insert (P[r]'(by omega)) B).card := Finset.card_le_card hsub_bsB
              rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_sdiff_of_subset hsub_bsB,
                hcard_ins, hcard_asB, hcard_bsB]
              omega
            have hmem' : (A', B') ∈ Pairs :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'F, hB'F, hdisj'⟩
            have hle := hmax _ hmem'
            dsimp only at hle; omega
        -- Dispatch on whether `P[1] ∈ F₀` or `P[1] ∈ F₁`!
        have hstep0 := List.isChain_iff_getElem.mp hPch 0 (by omega)
        rcases hstep0 with ⟨h1F0, _, _⟩ | ⟨h1F1, _, _⟩
        · exact haug F₀ F₁ hF₀ hF₁ hdisj rfl (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) h1F0
        · exact haug F₁ F₀ hF₁ hF₀ hdisj.symm (Nat.add_comm _ _)
            (fun _ _ => or_comm) (fun _ => and_comm) (fun _ => or_comm) h1F1
    · -- Direction 1: no directed path from `Src` to `Tgt` → partition violating `hpart`!
      let B : Finset E := Finset.univ.filter fun e =>
        ∃ (Q : List E) (hQ : Q ≠ []), Q.IsChain Arc ∧ Q.head hQ = e ∧ Tgt (Q.getLast hQ)
      let A : Finset E := Finset.univ \ B
      have hB_notSrc : ∀ e ∈ B, ¬Src e := by
        intro e he hsrc
        obtain ⟨Q, hQ, hQch, hQhead, hQlast⟩ := (Finset.mem_filter.mp he).2
        exact hEx ⟨Q, hQ, hQch, hQhead ▸ hsrc, hQlast⟩
      have hA_notTgt : ∀ e ∈ A, ¬Tgt e := by
        intro e he htgt
        refine (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩)
        exact ⟨[e], List.cons_ne_nil e [], List.isChain_singleton e, rfl, htgt⟩
      have hA_closed : ∀ x ∈ A, ∀ y : E, Arc x y → y ∈ A := by
        intro x hx y hxy
        by_contra hynotA
        have hyB : y ∈ B := by
          by_contra hnotB
          exact hynotA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnotB⟩)
        obtain ⟨Q, hQ, hQch, hQhead, hQlast⟩ := (Finset.mem_filter.mp hyB).2
        refine (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩)
        refine ⟨x :: Q, List.cons_ne_nil x Q, ?_, rfl, by rwa [List.getLast_cons hQ]⟩
        cases hQeq : Q with
        | nil => exact (hQ hQeq).elim
        | cons q0 qt =>
          have hq0 : q0 = y := by simpa [hQeq] using hQhead
          exact List.isChain_cons_cons.mpr ⟨hq0 ▸ hxy, hQeq ▸ hQch⟩
      let A₀ : Finset E := F₀ ∩ A
      let A₁ : Finset E := F₁ ∩ A
      have hA_reach : ∀ (F : Finset E), M.IsForest F →
          (∀ e ∈ A, ¬(e ∉ F ∧ M.IsForest (insert e F))) →
          (∀ e ∈ A, ∀ y ∈ F, e ∉ F → M.IsForest (insert e (F.erase y)) → y ∈ A) →
          ∀ e ∈ A, (M.toSimpleGraph (F ∩ A)).Reachable (M.end₁ e) (M.end₂ e) := by
        intro F hFF hnotT hcl e heA
        by_cases heF : e ∈ F
        · exact (SimpleGraph.Adj.reachable (G := M.toSimpleGraph (F ∩ A))
            ⟨e, Finset.mem_inter.mpr ⟨heF, heA⟩, Or.inl ⟨rfl, rfl⟩⟩)
        · have hnotIns : ¬M.IsForest (insert e F) := fun h => hnotT e heA ⟨heF, h⟩
          have hreachF : (M.toSimpleGraph F).Reachable (M.end₁ e) (M.end₂ e) := by
            by_contra hnr
            exact hnotIns ((M.isForest_insert_iff hFF heF).mpr hnr)
          obtain ⟨w⟩ := hreachF
          let p := w.toPath
          -- Every edge of `p` lies in `F ∩ A`!
          have hwalk_in : ∀ {a b : V} (q : (M.toSimpleGraph F).Walk a b),
              (∀ s ∈ q.edges, s ∈ p.1.edges) → (M.toSimpleGraph (F ∩ A)).Reachable a b := by
            intro a b q hq
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons u v w hadj rest ih =>
              have ⟨y, hyF, hend⟩ := hadj
              have hsy : s(M.end₁ y, M.end₂ y) ∈ p.1.edges := by
                have hmem : s(u, v) ∈ (Walk.cons hadj rest).edges := by simp
                have hmem' := hq _ hmem
                rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hmem'
                · rwa [Sym2.eq_swap]
              have hswap := M.isForest_swap_of_path_edge hFF heF hyF p.1 p.2 hsy
              have hyA : y ∈ A := hcl e heA y hyF heF hswap
              exact (SimpleGraph.Adj.reachable (G := M.toSimpleGraph (F ∩ A))
                ⟨y, Finset.mem_inter.mpr ⟨hyF, hyA⟩, hend⟩).trans
                (ih fun s hs => hq s (List.mem_cons_of_mem _ hs))
          exact hwalk_in p.1 (fun _ h => h)
      have hA_reach0 : ∀ e ∈ A, (M.toSimpleGraph A₀).Reachable (M.end₁ e) (M.end₂ e) :=
        hA_reach F₀ hF₀ (fun e he h => hA_notTgt e he (Or.inl h))
          (fun e he y hy hne hsw => hA_closed e he y (Or.inl ⟨hy, hne, hsw⟩))
      have hA_reach1 : ∀ e ∈ A, (M.toSimpleGraph A₁).Reachable (M.end₁ e) (M.end₂ e) :=
        hA_reach F₁ hF₁ (fun e he h => hA_notTgt e he (Or.inr h))
          (fun e he y hy hne hsw => hA_closed e he y (Or.inr ⟨hy, hne, hsw⟩))
      -- Therefore `A₀` and `A₁` have the exact same connected components!
      have hreach_eq : ∀ u v : V,
          (M.toSimpleGraph A₀).Reachable u v ↔ (M.toSimpleGraph A₁).Reachable u v := by
        have hdir : ∀ (S₁ S₂ : Finset E),
            (∀ e ∈ S₁, (M.toSimpleGraph S₂).Reachable (M.end₁ e) (M.end₂ e)) →
            ∀ u v : V, (M.toSimpleGraph S₁).Reachable u v → (M.toSimpleGraph S₂).Reachable u v := by
          intro S₁ S₂ h u v ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hadj _ ih =>
            obtain ⟨e, he, hend⟩ := hadj
            have he2 := h e he
            rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he2.trans ih
            · exact he2.symm.trans ih
        intro u v
        exact ⟨hdir A₀ A₁ (fun e he => hA_reach1 e (Finset.mem_inter.mp he).2) u v,
               hdir A₁ A₀ (fun e he => hA_reach0 e (Finset.mem_inter.mp he).2) u v⟩
      have hcomp_eq : cf_comp (M.toSimpleGraph A₀) = cf_comp (M.toSimpleGraph A₁) := by
        funext v; ext w; simp only [cf_comp, Finset.mem_filter, Finset.mem_univ, true_and]; exact hreach_eq v w
      -- Define canonical component coloring `φ : V → V` of `A₀`.
      have hcomp_ne : ∀ v : V, (cf_comp (M.toSimpleGraph A₀) v).Nonempty :=
        fun v => ⟨v, by simp [cf_comp]⟩
      let φ : V → V := fun v => (hcomp_ne v).choose
      have hφ_eq_iff : ∀ u v : V, φ u = φ v ↔ (M.toSimpleGraph A₀).Reachable u v := by
        intro u v
        constructor
        · intro heq
          have hu : φ u ∈ cf_comp (M.toSimpleGraph A₀) u := (hcomp_ne u).choose_spec
          have hv : φ v ∈ cf_comp (M.toSimpleGraph A₀) v := (hcomp_ne v).choose_spec
          rw [← heq] at hv
          exact ((Finset.mem_filter.mp hu).2).trans ((Finset.mem_filter.mp hv).2).symm
        · intro hr
          have hc : cf_comp (M.toSimpleGraph A₀) u = cf_comp (M.toSimpleGraph A₀) v :=
            (cf_comp_eq_iff _ u v).mpr hr
          have hchoose : ∀ {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty), S = T → hS.choose = hT.choose := by
            rintro S _ hS hT rfl; rfl
          exact hchoose (hcomp_ne u) (hcomp_ne v) hc
      have hφ_card : (Finset.univ.image φ).card = cf_numComp (M.toSimpleGraph A₀) := by
        unfold cf_numComp
        refine Finset.card_bij (fun c hc => cf_comp (M.toSimpleGraph A₀) c) ?_ ?_ ?_
        · intro c _; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
        · intro c₁ hc₁ c₂ hc₂ heq
          obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hc₁
          obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hc₂
          have hr1 : (M.toSimpleGraph A₀).Reachable u₁ (φ u₁) :=
            (Finset.mem_filter.mp (hcomp_ne u₁).choose_spec).2
          have hr2 : (M.toSimpleGraph A₀).Reachable u₂ (φ u₂) :=
            (Finset.mem_filter.mp (hcomp_ne u₂).choose_spec).2
          have hr12 : (M.toSimpleGraph A₀).Reachable (φ u₁) (φ u₂) := (cf_comp_eq_iff _ _ _).mp heq
          exact (hφ_eq_iff u₁ u₂).mpr ((hr1.trans hr12).trans hr2.symm)
        · intro C hC
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
          refine ⟨φ v, Finset.mem_image_of_mem _ (Finset.mem_univ v), ?_⟩
          exact (cf_comp_eq_iff _ (φ v) v).mpr ((Finset.mem_filter.mp (hcomp_ne v).choose_spec).2).symm
      -- Every edge crossing `φ` lies in `B ⊆ (F₀ \ A₀) ∪ (F₁ \ A₁)`.
      have hcross_sub : (Finset.univ.filter fun e : E => φ (M.end₁ e) ≠ φ (M.end₂ e)) ⊆
          (F₀ \ A₀) ∪ (F₁ \ A₁) := by
        intro e he
        have hne_φ : φ (M.end₁ e) ≠ φ (M.end₂ e) := (Finset.mem_filter.mp he).2
        have he_notA : e ∉ A := fun heA => hne_φ ((hφ_eq_iff _ _).mpr (hA_reach0 e heA))
        have heB : e ∈ B := by
          by_contra hnotB; exact he_notA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnotB⟩)
        have hnotSrc : ¬Src e := hB_notSrc e heB
        dsimp only [Src] at hnotSrc; push Not at hnotSrc
        by_cases h0 : e ∈ F₀
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h0, fun h => he_notA (Finset.mem_inter.mp h).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hnotSrc h0, fun h => he_notA (Finset.mem_inter.mp h).2⟩)
      have hcross_le : M.crossCount φ ≤ (F₀.card - A₀.card) + (F₁.card - A₁.card) := by
        unfold MGraph.crossCount
        calc (Finset.univ.filter fun e : E => φ (M.end₁ e) ≠ φ (M.end₂ e)).card
            ≤ ((F₀ \ A₀) ∪ (F₁ \ A₁)).card := Finset.card_le_card hcross_sub
          _ ≤ (F₀ \ A₀).card + (F₁ \ A₁).card := Finset.card_union_le _ _
          _ = (F₀.card - A₀.card) + (F₁.card - A₁.card) := by
              rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, Finset.card_sdiff_of_subset Finset.inter_subset_left]
      have hA0_eq : A₀.card + cf_numComp (M.toSimpleGraph A₀) = Fintype.card V :=
        M.forest_card_add_numComp (M.isForest_mono (S₁ := A₀) Finset.inter_subset_left hF₀)
      have hA1_eq : A₁.card + cf_numComp (M.toSimpleGraph A₁) = Fintype.card V :=
        M.forest_card_add_numComp (M.isForest_mono (S₁ := A₁) Finset.inter_subset_left hF₁)
      have hnum_eq : cf_numComp (M.toSimpleGraph A₀) = cf_numComp (M.toSimpleGraph A₁) := by
        simp [cf_numComp, hcomp_eq]
      have hA0_le : A₀.card ≤ F₀.card := Finset.card_le_card (s := A₀) Finset.inter_subset_left
      have hA1_le : A₁.card ≤ F₁.card := Finset.card_le_card (s := A₁) Finset.inter_subset_left
      have hp := hpart φ
      rw [hφ_card] at hp
      omega
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hF0_conn : (M.toSimpleGraph F₀).Connected :=
    (M.forest_connected_iff_card hF₀).mpr (by omega)
  have hF1_conn : (M.toSimpleGraph F₁).Connected :=
    (M.forest_connected_iff_card hF₁).mpr (by omega)
  exact ⟨F₀, F₁, hF₀, hF0_conn, hF₁, hF1_conn, hdisj⟩

/-! ### Section 3: Hierholzer's Eulerian Circuit, Core Multigraph `F₂`, and Harary–Nash-Williams Lifting -/

/-- A closed trail in `M` traversing every edge of `S` exactly once. -/
private structure MClosedTrail {V E : Type*} (M : MGraph V E) (S : Finset E) where
  steps : List (V × E)
  ne_nil : steps ≠ []
  nodup_edges : (steps.map Prod.snd).Nodup
  mem_edges : ∀ e : E, e ∈ steps.map Prod.snd ↔ e ∈ S
  valid_step : ∀ (i : Fin steps.length),
    let nxt : Fin steps.length := ⟨(i.1 + 1) % steps.length, Nat.mod_lt _ (List.length_pos_of_ne_nil ne_nil)⟩
    let e := steps[i.1].2
    (M.end₁ e = steps[i.1].1 ∧ M.end₂ e = steps[nxt.1].1) ∨
    (M.end₂ e = steps[i.1].1 ∧ M.end₁ e = steps[nxt.1].1)

private def MClosedTrail.rotate {V E : Type*} {M : MGraph V E} {S : Finset E}
    (T : MClosedTrail M S) (k : Fin T.steps.length) : MClosedTrail M S where
  steps := T.steps.drop k.1 ++ T.steps.take k.1
  ne_nil := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_drop, List.length_take, List.length_nil] at hlen
    omega
  nodup_edges := by
    have hperm : (T.steps.drop k.1 ++ T.steps.take k.1).Perm T.steps :=
      List.perm_append_comm.trans (by rw [List.take_append_drop])
    exact (hperm.map Prod.snd).nodup_iff.mpr T.nodup_edges
  mem_edges := by
    intro e
    have hperm : (T.steps.drop k.1 ++ T.steps.take k.1).Perm T.steps :=
      List.perm_append_comm.trans (by rw [List.take_append_drop])
    rw [(hperm.map Prod.snd).mem_iff]
    exact T.mem_edges e
  valid_step := by
    intro i
    let L := T.steps.length
    have hLpos : 0 < L := List.length_pos_of_ne_nil T.ne_nil
    have hlen' : (T.steps.drop k.1 ++ T.steps.take k.1).length = L := by
      simp only [List.length_append, List.length_drop, List.length_take]; omega
    have hget : ∀ (j : ℕ) (hj : j < (T.steps.drop k.1 ++ T.steps.take k.1).length),
        (T.steps.drop k.1 ++ T.steps.take k.1)[j]'hj = T.steps[(j + k.1) % L]'(Nat.mod_lt _ hLpos) := by
      intro j hj
      by_cases hlt : j < L - k.1
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_drop]
        congr 1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_drop, List.getElem_take]
        congr 1
        have heq : j + k.1 = (j - (L - k.1)) + L := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [hget i.1 i.2, hget ((i.1 + 1) % _) (Nat.mod_lt _ (by omega))]
    have hmod : (((i.1 + 1) % (T.steps.drop k.1 ++ T.steps.take k.1).length) + k.1) % L =
        (((i.1 + k.1) % L) + 1) % L := by
      have h1 : (i.1 + 1) % (T.steps.drop k.1 ++ T.steps.take k.1).length = (i.1 + 1) % L :=
        congrArg ((i.1 + 1) % ·) hlen'
      rw [h1, Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; omega
    have hv := T.valid_step ⟨(i.1 + k.1) % L, Nat.mod_lt _ hLpos⟩
    simpa only [hmod] using hv

private def MClosedTrail.splice {V E : Type*} [DecidableEq E] {M : MGraph V E} {S₁ S₂ : Finset E}
    (T₁ : MClosedTrail M S₁) (T₂ : MClosedTrail M S₂) (hdisj : Disjoint S₁ S₂)
    (hstart : (T₁.steps[0]'(List.length_pos_of_ne_nil T₁.ne_nil)).1 =
      (T₂.steps[0]'(List.length_pos_of_ne_nil T₂.ne_nil)).1) :
    MClosedTrail M (S₁ ∪ S₂) where
  steps := T₁.steps ++ T₂.steps
  ne_nil := List.append_ne_nil_of_left_ne_nil T₁.ne_nil T₂.steps
  nodup_edges := by
    rw [List.map_append, List.nodup_append]
    refine ⟨T₁.nodup_edges, T₂.nodup_edges, fun e₁ h1 e₂ h2 heq => ?_⟩
    subst heq
    exact Finset.disjoint_left.mp hdisj ((T₁.mem_edges e₁).mp h1) ((T₂.mem_edges e₁).mp h2)
  mem_edges := by
    intro e
    rw [List.map_append, List.mem_append, Finset.mem_union, T₁.mem_edges e, T₂.mem_edges e]
  valid_step := by
    intro i
    let L₁ := T₁.steps.length
    let L₂ := T₂.steps.length
    have hL₁ : 0 < L₁ := List.length_pos_of_ne_nil T₁.ne_nil
    have hL₂ : 0 < L₂ := List.length_pos_of_ne_nil T₂.ne_nil
    have hlen : (T₁.steps ++ T₂.steps).length = L₁ + L₂ := List.length_append
    dsimp only
    by_cases h1 : i.1 < L₁
    · rw [List.getElem_append_left h1]
      by_cases h1' : i.1 + 1 < L₁
      · have hmod : (i.1 + 1) % (T₁.steps ++ T₂.steps).length = i.1 + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hmod1 : (i.1 + 1) % T₁.steps.length = i.1 + 1 := Nat.mod_eq_of_lt h1'
        have hv := T₁.valid_step ⟨i.1, h1⟩
        simp only [hmod, List.getElem_append_left h1']
        simpa only [hmod1] using hv
      · have hi_eq : i.1 + 1 = T₁.steps.length := by omega
        have hmod : (i.1 + 1) % (T₁.steps ++ T₂.steps).length = T₁.steps.length :=
          by rw [hi_eq]; exact Nat.mod_eq_of_lt (by omega)
        have hmod1 : (i.1 + 1) % T₁.steps.length = 0 := by rw [hi_eq, Nat.mod_self]
        have hv := T₁.valid_step ⟨i.1, h1⟩
        simp only [hmod, List.getElem_append_right (le_refl T₁.steps.length), Nat.sub_self, ← hstart]
        simpa only [hmod1] using hv
    · have hge : T₁.steps.length ≤ i.1 := by omega
      rw [List.getElem_append_right hge]
      by_cases h2' : i.1 + 1 < L₁ + L₂
      · have hmod : (i.1 + 1) % (T₁.steps ++ T₂.steps).length = i.1 + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hmod2 : (i.1 - T₁.steps.length + 1) % T₂.steps.length = i.1 - T₁.steps.length + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hv := T₂.valid_step ⟨i.1 - T₁.steps.length, by omega⟩
        simp only [hmod, List.getElem_append_right (show T₁.steps.length ≤ i.1 + 1 by omega)]
        have heq : i.1 + 1 - T₁.steps.length = i.1 - T₁.steps.length + 1 := by omega
        simpa only [hmod2, heq] using hv
      · have hmod : (i.1 + 1) % (T₁.steps ++ T₂.steps).length = 0 := by
          rw [show i.1 + 1 = (T₁.steps ++ T₂.steps).length by omega, Nat.mod_self]
        have hmod2 : (i.1 - T₁.steps.length + 1) % T₂.steps.length = 0 := by
          rw [show i.1 - T₁.steps.length + 1 = T₂.steps.length by omega, Nat.mod_self]
        have hv := T₂.valid_step ⟨i.1 - T₁.steps.length, by omega⟩
        simp only [hmod, List.getElem_append_left hL₁, hstart]
        simpa only [hmod2] using hv

/-- Recursive open trail in `M` using distinct edges from `D`, starting at `v` and ending at `w`. -/
private def MIsOpenTrail {V E : Type*} (M : MGraph V E) (D : Finset E) :
    V → V → List (V × E) → Prop
  | v, w, [] => v = w
  | v, w, (u, e) :: t =>
      u = v ∧ e ∈ D ∧ e ∉ t.map Prod.snd ∧
      ∃ z : V, ((M.end₁ e = v ∧ M.end₂ e = z) ∨ (M.end₂ e = v ∧ M.end₁ e = z)) ∧
        MIsOpenTrail M D z w t

private lemma cf_openTrail_nodup {V E : Type*} {M : MGraph V E} {D : Finset E} :
    ∀ {v w : V} {L : List (V × E)}, MIsOpenTrail M D v w L →
      (L.map Prod.snd).Nodup ∧ ∀ e ∈ L.map Prod.snd, e ∈ D
  | _, _, [], _ => ⟨List.nodup_nil, by simp⟩
  | _, _, (_, _) :: _, ⟨_, heD, henot, _, _, ht⟩ => by
    have ⟨hnd, hsub⟩ := cf_openTrail_nodup ht
    exact ⟨List.nodup_cons.mpr ⟨henot, hnd⟩, fun e he => by
      rcases List.mem_cons.mp he with rfl | he'
      · exact heD
      · exact hsub e he'⟩

private lemma cf_openTrail_parity {V E : Type*} [DecidableEq V] [DecidableEq E]
    {M : MGraph V E} {D : Finset E} :
    ∀ {v w : V} {L : List (V × E)}, MIsOpenTrail M D v w L →
      ∀ x : V, Odd (M.degIn (L.map Prod.snd).toFinset x) ↔ (v ≠ w ∧ (x = v ∨ x = w))
  | _, _, [], h => by
    subst h; intro x; simp [MGraph.degIn_empty]
  | v, w, (u, e) :: t, ⟨hu, _, henot, z, hez, ht⟩ => by
    subst u
    intro x
    have ih := cf_openTrail_parity ht x
    have he_not_fin : e ∉ (t.map Prod.snd).toFinset := fun h => henot (List.mem_toFinset.mp h)
    have hdeg : M.degIn (((v, e) :: t).map Prod.snd).toFinset x =
        M.degIn (t.map Prod.snd).toFinset x + if M.end₁ e = x ∨ M.end₂ e = x then 1 else 0 := by
      simp only [List.map_cons, List.toFinset_cons]
      exact M.degIn_insert_of_notMem he_not_fin x
    have hvz : v ≠ z := by
      rcases hez with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h => M.ne e (h1.trans (h.trans h2.symm))
      · exact fun h => M.ne e (h2.trans (h.symm.trans h1.symm))
    have hinc_iff : (M.end₁ e = x ∨ M.end₂ e = x) ↔ (x = v ∨ x = z) := by
      rcases hez with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, eq_comm, or_comm]
    rw [hdeg]
    by_cases hinc : M.end₁ e = x ∨ M.end₂ e = x
    · simp only [hinc, ↓reduceIte, Nat.odd_add_one, ih]
      have hx : x = v ∨ x = z := hinc_iff.mp hinc
      rcases hx with rfl | rfl
      · by_cases hxw : x = w
        · subst hxw; simp [hvz.symm]
        · simp [hxw, hvz]
      · by_cases hxw : x = w
        · subst hxw; simp [hvz]
        · simp [hxw, hvz.symm]
    · simp only [hinc, ↓reduceIte, Nat.add_zero, ih]
      have hnx : x ≠ v ∧ x ≠ z := not_or.mp (fun h => hinc (hinc_iff.mpr h))
      by_cases hxw : x = w
      · subst hxw
        simp [hnx.1, hnx.2, Ne.symm hnx.1, Ne.symm hnx.2]
      · simp [hnx.1, hnx.2, hxw]

private lemma cf_openTrail_snoc {V E : Type*} {M : MGraph V E} {D : Finset E} :
    ∀ {v w w' : V} {L : List (V × E)} {e : E},
      MIsOpenTrail M D v w L → e ∈ D → e ∉ L.map Prod.snd →
      ((M.end₁ e = w ∧ M.end₂ e = w') ∨ (M.end₂ e = w ∧ M.end₁ e = w')) →
      MIsOpenTrail M D v w' (L ++ [(w, e)])
  | _, _, _, [], _, rfl, heD, _, hew => ⟨rfl, heD, by simp, _, hew, rfl⟩
  | _, w, _, (u, e₀) :: t, e, ⟨hu, he0D, he0not, z, hez, ht⟩, heD, henot, hew => by
    subst hu
    rw [List.map_cons, List.mem_cons, not_or] at henot
    refine ⟨rfl, he0D, ?_, z, hez, cf_openTrail_snoc ht heD henot.2 hew⟩
    change e₀ ∉ (t ++ [(w, e)]).map Prod.snd
    rw [List.map_append, List.mem_append, not_or]
    exact ⟨he0not, by simp [Ne.symm henot.1]⟩

private def cf_openTrail_toClosed {V E : Type*} [DecidableEq E] {M : MGraph V E} {D : Finset E}
    {v₀ : V} {L : List (V × E)} (hL : L ≠ []) (ht : MIsOpenTrail M D v₀ v₀ L) :
    MClosedTrail M (L.map Prod.snd).toFinset := by
  have ⟨hnd, _⟩ := cf_openTrail_nodup ht
  -- Prove step validity for any open trail `Q` from `a` to `b`.
  have hstep : ∀ {a b : V} (Q : List (V × E)), MIsOpenTrail M D a b Q →
      (∀ hQ : Q ≠ [], (Q[0]'(List.length_pos_of_ne_nil hQ)).1 = a) ∧
      ∀ (i : ℕ) (hi : i < Q.length),
        let e := (Q[i]'hi).2
        let nxtV := if h : i + 1 < Q.length then (Q[i + 1]'h).1 else b
        (M.end₁ e = (Q[i]'hi).1 ∧ M.end₂ e = nxtV) ∨
        (M.end₂ e = (Q[i]'hi).1 ∧ M.end₁ e = nxtV) := by
    intro a b Q
    induction Q generalizing a with
    | nil => intro _; exact ⟨fun h => (h rfl).elim, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | cons p t ih =>
      rcases p with ⟨u, e⟩
      rintro ⟨hu, _, _, z, hez, ht'⟩
      subst hu
      obtain ⟨ht_head, ht_step⟩ := ih ht'
      refine ⟨fun _ => rfl, fun i hi => ?_⟩
      cases i with
      | zero =>
        by_cases htne : t = []
        · subst htne; dsimp [MIsOpenTrail] at ht'; subst ht'; simpa using hez
        · have h1 : 0 + 1 < ((u, e) :: t).length := by simp [List.length_pos_of_ne_nil htne]
          dsimp only
          simp only [h1, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, ht_head htne]
          exact hez
      | succ i' =>
        have hi' : i' < t.length := by simpa using hi
        have hrec := ht_step i' hi'
        dsimp only at hrec ⊢
        by_cases hlt : i' + 1 < t.length
        · have hlt' : i' + 1 + 1 < ((u, e) :: t).length := by simpa using hlt
          simpa only [hlt, hlt', ↓reduceDIte, List.getElem_cons_succ] using hrec
        · have hlt' : ¬(i' + 1 + 1 < ((u, e) :: t).length) := by simpa using hlt
          simpa only [hlt, hlt', ↓reduceDIte, List.getElem_cons_succ] using hrec
  obtain ⟨hhead, hvalid⟩ := hstep L ht
  refine ⟨L, hL, hnd, fun e => List.mem_toFinset.symm, fun i => ?_⟩
  have hv := hvalid i.1 i.2
  dsimp only at hv ⊢
  by_cases hlt : i.1 + 1 < L.length
  · have hmod : (i.1 + 1) % L.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
    simpa only [hlt, ↓reduceDIte, hmod] using hv
  · have hmod : (i.1 + 1) % L.length = 0 := by
      rw [show i.1 + 1 = L.length by omega, Nat.mod_self]
    simpa only [hlt, ↓reduceDIte, hmod, hhead hL] using hv

/-- Given an even-degree edge set `D` and a vertex `v₀` incident to `D`, there is a closed trail
on a nonempty subset `S ⊆ D` starting at `v₀`. -/
private lemma cf_exists_closedTrail_at {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {D : Finset E} (heven : ∀ v : V, Even (M.degIn D v))
    {v₀ : V} (hdeg : 1 ≤ M.degIn D v₀) :
    ∃ S ⊆ D, S.Nonempty ∧ ∃ T : MClosedTrail M S,
      (T.steps[0]'(List.length_pos_of_ne_nil T.ne_nil)).1 = v₀ := by
  classical
  let Good (n : ℕ) : Prop :=
    ∃ (w : V) (L : List (V × E)), L.length = n ∧ MIsOpenTrail M D v₀ w L
  have h1 : Good 1 := by
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hdeg
    obtain ⟨he0D, hinc⟩ := Finset.mem_filter.mp he₀
    rcases hinc with h1 | h2
    · exact ⟨M.end₂ e₀, [(v₀, e₀)], rfl, rfl, he0D, by simp, M.end₂ e₀, Or.inl ⟨h1, rfl⟩, rfl⟩
    · exact ⟨M.end₁ e₀, [(v₀, e₀)], rfl, rfl, he0D, by simp, M.end₁ e₀, Or.inr ⟨h2, rfl⟩, rfl⟩
  have hbound : ∀ n, Good n → n ≤ D.card := by
    rintro n ⟨w, L, rfl, ht⟩
    obtain ⟨hnd, hsub⟩ := cf_openTrail_nodup ht
    calc L.length = (L.map Prod.snd).length := (List.length_map _).symm
      _ = (L.map Prod.snd).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ D.card := Finset.card_le_card fun e he => hsub e (List.mem_toFinset.mp he)
  let NSet : Finset ℕ := (Finset.range (D.card + 1)).filter Good
  have hNne : NSet.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound 1 h1; omega), h1⟩⟩
  obtain ⟨nmax, hnmax_mem, hnmax⟩ := Finset.exists_max_image NSet id hNne
  obtain ⟨_, w, L, hLlen, ht⟩ := Finset.mem_filter.mp hnmax_mem
  have h1le : 1 ≤ nmax := hnmax 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound 1 h1; omega), h1⟩)
  have hLne : L ≠ [] := fun h => by simp [h] at hLlen; omega
  have hw_eq : w = v₀ := by
    by_contra hne
    set S := (L.map Prod.snd).toFinset
    have hSD : S ⊆ D := fun e he => (cf_openTrail_nodup ht).2 e (List.mem_toFinset.mp he)
    have hodd_w : Odd (M.degIn S w) := (cf_openTrail_parity ht w).mpr ⟨Ne.symm hne, Or.inr rfl⟩
    have hev_w : Even (M.degIn D w) := heven w
    have hpos : 1 ≤ M.degIn (D \ S) w := by
      rw [M.degIn_sdiff hSD w]
      obtain ⟨a, ha⟩ := hodd_w
      obtain ⟨b, hb⟩ := hev_w
      have hle : M.degIn S w ≤ M.degIn D w := Finset.card_le_card (Finset.filter_subset_filter _ hSD)
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    obtain ⟨heDS, hinc⟩ := Finset.mem_filter.mp he
    obtain ⟨heD, henotS⟩ := Finset.mem_sdiff.mp heDS
    have henotL : e ∉ L.map Prod.snd := fun h => henotS (List.mem_toFinset.mpr h)
    have hgood_next : Good (nmax + 1) := by
      rcases hinc with h1' | h2'
      · exact ⟨M.end₂ e, L ++ [(w, e)], by simp [hLlen], cf_openTrail_snoc ht heD henotL (Or.inl ⟨h1', rfl⟩)⟩
      · exact ⟨M.end₁ e, L ++ [(w, e)], by simp [hLlen], cf_openTrail_snoc ht heD henotL (Or.inr ⟨h2', rfl⟩)⟩
    have hle_max := hnmax (nmax + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hbound (nmax + 1) hgood_next; omega), hgood_next⟩)
    dsimp at hle_max; omega
  subst hw_eq
  refine ⟨(L.map Prod.snd).toFinset, fun e he => (cf_openTrail_nodup ht).2 e (List.mem_toFinset.mp he), ?_,
    cf_openTrail_toClosed hLne ht, ?_⟩
  · cases hLeq : L with
    | nil => exact (hLne hLeq).elim
    | cons p _ => exact ⟨p.2, by simp⟩
  · have hhead : ∀ {Q : List (V × E)} (hQ : Q ≠ []), MIsOpenTrail M D w w Q →
        (Q[0]'(List.length_pos_of_ne_nil hQ)).1 = w := by
      intro Q hQ hQt
      cases Q with
      | nil => exact (hQ rfl).elim
      | cons p t => exact hQt.1
    exact hhead hLne ht

/-- **Hierholzer's Theorem**: every nonempty even-degree edge set `D` whose active vertices are
mutually reachable admits a `MClosedTrail M D`. -/
private lemma cf_exists_closedTrail {V E : Type*} [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) {D : Finset E} (hDne : D.Nonempty)
    (heven : ∀ v : V, Even (M.degIn D v))
    (hconn : ∀ u v : V, 1 ≤ M.degIn D u → 1 ≤ M.degIn D v → (M.toSimpleGraph D).Reachable u v) :
    Nonempty (MClosedTrail M D) := by
  classical
  let GoodS : Finset (Finset E) := D.powerset.filter fun S => Nonempty (MClosedTrail M S)
  have hGoodS_ne : GoodS.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hDne
    have hdeg0 : 1 ≤ M.degIn D (M.end₁ e₀) :=
      Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, Or.inl rfl⟩⟩
    obtain ⟨S₀, hS₀D, _, T₀, _⟩ := cf_exists_closedTrail_at M heven hdeg0
    exact ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS₀D, ⟨T₀⟩⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image GoodS Finset.card hGoodS_ne
  obtain ⟨hSpow, ⟨TS⟩⟩ := Finset.mem_filter.mp hSmem
  have hSD : S ⊆ D := Finset.mem_powerset.mp hSpow
  by_cases hSD_eq : S = D
  · exact ⟨hSD_eq ▸ TS⟩
  · exfalso
    set R := D \ S
    have hRne : R.Nonempty := Finset.sdiff_nonempty.mpr fun h => hSD_eq (Finset.Subset.antisymm hSD h)
    have hS_ne : S.Nonempty := by
      have h0 := List.length_pos_of_ne_nil TS.ne_nil
      exact ⟨(TS.steps[0]'h0).2, (TS.mem_edges _).mp (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)⟩
    -- Find a vertex `w` incident to both `S` and `R`!
    obtain ⟨eS, heS⟩ := hS_ne
    obtain ⟨eR, heR⟩ := hRne
    have hdegS_u : 1 ≤ M.degIn S (M.end₁ eS) := Finset.card_pos.mpr ⟨eS, Finset.mem_filter.mpr ⟨heS, Or.inl rfl⟩⟩
    have hdegD_u : 1 ≤ M.degIn D (M.end₁ eS) := Finset.card_pos.mpr ⟨eS, Finset.mem_filter.mpr ⟨hSD heS, Or.inl rfl⟩⟩
    have hdegD_v : 1 ≤ M.degIn D (M.end₁ eR) := Finset.card_pos.mpr ⟨eR, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp heR).1, Or.inl rfl⟩⟩
    have hex_shared : ∃ w : V, 1 ≤ M.degIn S w ∧ 1 ≤ M.degIn R w := by
      by_cases hvS : 1 ≤ M.degIn S (M.end₁ eR)
      · exact ⟨M.end₁ eR, hvS, Finset.card_pos.mpr ⟨eR, Finset.mem_filter.mpr ⟨heR, Or.inl rfl⟩⟩⟩
      · obtain ⟨walk⟩ := hconn (M.end₁ eS) (M.end₁ eR) hdegD_u hdegD_v
        have hcross : ∀ {a b : V} (q : (M.toSimpleGraph D).Walk a b),
            1 ≤ M.degIn S a → ¬(1 ≤ M.degIn S b) →
            ∃ x y : V, (M.toSimpleGraph D).Adj x y ∧ 1 ≤ M.degIn S x ∧ ¬(1 ≤ M.degIn S y) := by
          intro a b q
          induction q with
          | nil => intro ha hb; exact (hb ha).elim
          | @cons a c b hadj rest ih =>
            intro ha hb
            by_cases hc : 1 ≤ M.degIn S c
            · exact ih hc hb
            · exact ⟨a, c, hadj, ha, hc⟩
        obtain ⟨x, y, ⟨e, heD, hend⟩, hxS, hnyS⟩ := hcross walk hdegS_u hvS
        have henotS : e ∉ S := by
          intro heS'
          apply hnyS
          exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heS', by
            rcases hend with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]⟩⟩
        have heR' : e ∈ R := Finset.mem_sdiff.mpr ⟨heD, henotS⟩
        exact ⟨x, hxS, Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heR', by
          rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]⟩⟩⟩
    obtain ⟨w, hwS, hwR⟩ := hex_shared
    -- `w` appears as `TS.steps[k].1` for some `k`!
    have hex_k : ∃ k : Fin TS.steps.length, TS.steps[k.1].1 = w := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp hwS
      obtain ⟨heS', hinc⟩ := Finset.mem_filter.mp he
      have hmem := (TS.mem_edges e).mpr heS'
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
      obtain ⟨idx, hidx, hpidx⟩ := List.getElem_of_mem hp
      have hv := TS.valid_step ⟨idx, hidx⟩
      dsimp only at hv
      have heeq : TS.steps[idx].2 = e := by rw [hpidx]; exact hpe
      rw [heeq] at hv
      set nxt : Fin TS.steps.length := ⟨(idx + 1) % TS.steps.length, Nat.mod_lt _ (List.length_pos_of_ne_nil TS.ne_nil)⟩
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc with hw1 | hw2
      · exact ⟨⟨idx, hidx⟩, h1.symm.trans hw1⟩
      · exact ⟨nxt, h2.symm.trans hw2⟩
      · exact ⟨nxt, h2.symm.trans hw1⟩
      · exact ⟨⟨idx, hidx⟩, h1.symm.trans hw2⟩
    obtain ⟨k, hk⟩ := hex_k
    let TS' := TS.rotate k
    have hTS'_start : (TS'.steps[0]'(List.length_pos_of_ne_nil TS'.ne_nil)).1 = w := by
      have hget : (TS.steps.drop k.1 ++ TS.steps.take k.1)[0]'(by
          simp only [List.length_append, List.length_drop, List.length_take]; have := k.2; omega) =
          TS.steps[k.1] := by
        rw [List.getElem_append_left (by simp only [List.length_drop]; have := k.2; omega)]
        simp
      exact (congrArg Prod.fst hget).trans hk
    -- Every vertex in `S` has even degree (by `cf_openTrail_parity`? Even simpler: `TS` enters & leaves every vertex equally!).
    have heven_S : ∀ v : V, Even (M.degIn S v) := by
      -- Count via `TS.steps`: every edge `TS.steps[i].2` has one endpoint `TS.steps[i].1` and one `TS.steps[(i+1)%L].1`!
      intro v
      let L := TS.steps.length
      have hLpos : 0 < L := List.length_pos_of_ne_nil TS.ne_nil
      let c1 := (Finset.univ.filter fun i : Fin L => TS.steps[i.1].1 = v).card
      have hdeg_eq : M.degIn S v = 2 * c1 := by
        let f : Fin L → E := fun i => TS.steps[i.1].2
        have hfinj : Function.Injective f := fun i j hij => by
          have h := (List.nodup_iff_injective_getElem.mp TS.nodup_edges)
            (a₁ := ⟨i.1, by simp only [List.length_map]; exact i.2⟩)
            (a₂ := ⟨j.1, by simp only [List.length_map]; exact j.2⟩) (by simpa [f] using hij)
          exact Fin.ext (by simpa using congrArg Fin.val h)
        have hS_eq : S = Finset.univ.image f := by
          ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
          rw [← TS.mem_edges e, List.mem_map]
          constructor
          · rintro ⟨p, hp, rfl⟩; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp; exact ⟨⟨idx, hidx⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact ⟨TS.steps[i.1], List.getElem_mem _, rfl⟩
        -- An edge `f i` is incident to `v` iff `steps[i].1 = v` OR `steps[(i+1)%L].1 = v` (disjoint because `M.ne`!).
        let nxt : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩
        have hinc_iff : ∀ i : Fin L, (M.end₁ (f i) = v ∨ M.end₂ (f i) = v) ↔
            TS.steps[i.1].1 = v ∨ TS.steps[(nxt i).1].1 = v := by
          intro i
          have hv := TS.valid_step i
          rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [L, f, nxt, h1, h2, or_comm]
        have hdisj_i : Disjoint (Finset.univ.filter fun i : Fin L => TS.steps[i.1].1 = v)
            (Finset.univ.filter fun i : Fin L => TS.steps[(nxt i).1].1 = v) := by
          refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
          have p1 := (Finset.mem_filter.mp h1).2
          have p2 := (Finset.mem_filter.mp h2).2
          have hv := TS.valid_step i
          rcases hv with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact M.ne (TS.steps[i.1].2) (a1.trans (p1.trans (p2.symm.trans a2.symm)))
          · exact M.ne (TS.steps[i.1].2) (a2.trans (p2.trans (p1.symm.trans a1.symm)))
        have hnxt_bij : (Finset.univ.filter fun i : Fin L => TS.steps[(nxt i).1].1 = v).card = c1 := by
          refine Finset.card_bij (fun i _ => nxt i) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i _ j _ heq
            have hval := congrArg Fin.val heq
            dsimp [nxt] at hval
            by_cases hi : i.1 + 1 < L <;> by_cases hj : j.1 + 1 < L
            · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; exact Fin.ext (by omega)
            · rw [Nat.mod_eq_of_lt hi, show j.1 + 1 = L by omega, Nat.mod_self] at hval; omega
            · rw [Nat.mod_eq_of_lt hj, show i.1 + 1 = L by omega, Nat.mod_self] at hval; omega
            · exact Fin.ext (by omega)
          · intro j hj
            let prev : Fin L := ⟨(j.1 + L - 1) % L, Nat.mod_lt _ hLpos⟩
            have hn : nxt prev = j := by
              apply Fin.ext; dsimp [nxt, prev]
              by_cases hj0 : j.1 = 0
              · have h1 : (0 + L - 1) % L = L - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                rw [hj0, h1, show L - 1 + 1 = L by omega, Nat.mod_self]
              · have h1 : (j.1 + L - 1) % L = j.1 - 1 := by
                  rw [show j.1 + L - 1 = (j.1 - 1) + L by omega, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [h1, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
            exact ⟨prev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hn]; exact (Finset.mem_filter.mp hj).2⟩, hn⟩
        unfold MGraph.degIn
        rw [hS_eq, Finset.filter_image, Finset.card_image_of_injective _ hfinj]
        have hfilt_eq : (Finset.univ.filter fun i : Fin L => M.end₁ (f i) = v ∨ M.end₂ (f i) = v) =
            (Finset.univ.filter fun i : Fin L => TS.steps[i.1].1 = v) ∪
            (Finset.univ.filter fun i : Fin L => TS.steps[(nxt i).1].1 = v) := by
          ext i; simp [hinc_iff i]
        rw [hfilt_eq, Finset.card_union_of_disjoint hdisj_i, hnxt_bij]; omega
      exact ⟨c1, by omega⟩
    have heven_R : ∀ v : V, Even (M.degIn R v) := by
      intro v
      rw [M.degIn_sdiff hSD v]
      obtain ⟨a, ha⟩ := heven v
      obtain ⟨b, hb⟩ := heven_S v
      exact ⟨a - b, by omega⟩
    obtain ⟨S', hS'R, hS'ne, TS'', hTS''_start⟩ := cf_exists_closedTrail_at M heven_R hwR
    have hdisj_SS' : Disjoint S S' := Disjoint.mono_right hS'R Finset.disjoint_sdiff
    have hTunion : MClosedTrail M (S ∪ S') := TS'.splice TS'' hdisj_SS' (hTS'_start.trans hTS''_start.symm)
    have hmem_u : S ∪ S' ∈ GoodS :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hSD (hS'R.trans Finset.sdiff_subset)), ⟨hTunion⟩⟩
    have hle := hSmax (S ∪ S') hmem_u
    rw [Finset.card_union_of_disjoint hdisj_SS'] at hle
    have hpos := Finset.card_pos.mpr hS'ne
    omega

/-! #### Root Multigraph `cf_rootMGraph` and Core Multigraph `F₂` -/

private noncomputable def cf_rootMGraph {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v) :
    MGraph (Finset α ⊕ α) α where
  end₁ u := (rootInc_two_endpoints hclaw hclosed u).choose
  end₂ u := (rootInc_two_endpoints hclaw hclosed u).choose_spec.choose
  ne u := (rootInc_two_endpoints hclaw hclosed u).choose_spec.choose_spec.1

private lemma cf_rootMGraph_inc_iff {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    (u : α) (w : Finset α ⊕ α) :
    rootInc H u w ↔ (cf_rootMGraph H hclaw hclosed).end₁ u = w ∨
      (cf_rootMGraph H hclaw hclosed).end₂ u = w := by
  have hspec := (rootInc_two_endpoints hclaw hclosed u).choose_spec.choose_spec.2 w
  exact ⟨fun h => (hspec.mp h).imp Eq.symm Eq.symm, fun h => hspec.mpr (h.imp Eq.symm Eq.symm)⟩

private lemma cf_rootMGraph_simple {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    {u₁ u₂ : α} (h : (cf_rootMGraph H hclaw hclosed).sameEnds u₁ u₂) : u₁ = u₂ := by
  set FM := cf_rootMGraph H hclaw hclosed
  have h1a : rootInc H u₁ (FM.end₁ u₁) := (cf_rootMGraph_inc_iff hclaw hclosed u₁ _).mpr (Or.inl rfl)
  have h1b : rootInc H u₁ (FM.end₂ u₁) := (cf_rootMGraph_inc_iff hclaw hclosed u₁ _).mpr (Or.inr rfl)
  have h2a : rootInc H u₂ (FM.end₁ u₂) := (cf_rootMGraph_inc_iff hclaw hclosed u₂ _).mpr (Or.inl rfl)
  have h2b : rootInc H u₂ (FM.end₂ u₂) := (cf_rootMGraph_inc_iff hclaw hclosed u₂ _).mpr (Or.inr rfl)
  rcases h with ⟨p, q⟩ | ⟨p, q⟩
  · exact unique_of_rootAdj hclaw hclosed (FM.ne u₁) h1a h1b (p ▸ h2a) (q ▸ h2b)
  · exact unique_of_rootAdj hclaw hclosed (FM.ne u₁) h1a h1b (p.symm ▸ h2b) (q.symm ▸ h2a)

private lemma cf_rootMGraph_toSimpleGraph {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v) :
    (cf_rootMGraph H hclaw hclosed).toSimpleGraph Finset.univ = rootGraph H := by
  ext w₁ w₂
  constructor
  · rintro ⟨u, _, h⟩
    have h1 := (cf_rootMGraph_inc_iff hclaw hclosed u w₁).mpr (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
    have h2 := (cf_rootMGraph_inc_iff hclaw hclosed u w₂).mpr (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
    have hne : w₁ ≠ w₂ := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (cf_rootMGraph H hclaw hclosed).ne u
      · exact ((cf_rootMGraph H hclaw hclosed).ne u).symm
    exact ⟨hne, u, h1, h2⟩
  · rintro ⟨hne, u, h1, h2⟩
    have hi1 := (cf_rootMGraph_inc_iff hclaw hclosed u w₁).mp h1
    have hi2 := (cf_rootMGraph_inc_iff hclaw hclosed u w₂).mp h2
    refine ⟨u, Finset.mem_univ u, ?_⟩
    rcases hi1 with rfl | rfl <;> rcases hi2 with rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hne rfl).elim

/-- Minimum degree of any graph is at least its vertex connectivity. -/
private lemma cf_vertexConnectivity_le_deg {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (u : α) :
    vertexConnectivity H ≤ (Finset.univ.filter (H.Adj u)).card := by
  by_cases hcard : Fintype.card α ≤ 1
  · simp [vertexConnectivity, hcard]
  · have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (not_le.mp hcard)
    set N := Finset.univ.filter (H.Adj u)
    by_cases hall : N.card = Fintype.card α - 1
    · rw [hall]; exact vertexConnectivity_le_card_sub_one H
    · have hlt : N.card < Fintype.card α - 1 := by
        have hsub : N ⊆ Finset.univ.erase u := fun x hx =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.ne.symm, Finset.mem_univ x⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
        omega
      have hex_v : ∃ v : α, v ≠ u ∧ ¬H.Adj u v := by
        by_contra h
        push Not at h
        have hEq : N = Finset.univ.erase u := by
          ext x; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          exact ⟨fun hx => hx.ne.symm, fun hx => h x hx⟩
        have := congrArg Finset.card hEq
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at this
        omega
      obtain ⟨v, hvu, hnuv⟩ := hex_v
      have hu_compl : u ∈ ((N : Finset α) : Set α)ᶜ := by simp [N]
      have hv_compl : v ∈ ((N : Finset α) : Set α)ᶜ := by simp [N, hnuv]
      refine vertexConnectivity_le_of_not_connected_compl (S := N) ?_
      intro hconn
      obtain ⟨w⟩ := hconn ⟨u, hu_compl⟩ ⟨v, hv_compl⟩
      cases w with
      | nil => exact hvu rfl
      | @cons _ c _ hadj _ =>
        exact c.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c.1, hadj⟩)

/-- Every edge `u` of `cf_rootMGraph H` satisfies `deg(end₁ u) + deg(end₂ u) ≥ κ(H) + 2`. -/
private lemma cf_rootMGraph_edge_deg_sum {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v) (u : α) :
    vertexConnectivity H + 2 ≤
      (cf_rootMGraph H hclaw hclosed).deg ((cf_rootMGraph H hclaw hclosed).end₁ u) +
      (cf_rootMGraph H hclaw hclosed).deg ((cf_rootMGraph H hclaw hclosed).end₂ u) := by
  classical
  set FM := cf_rootMGraph H hclaw hclosed
  set S₁ : Finset α := (Finset.univ.filter fun v : α => FM.end₁ v = FM.end₁ u ∨ FM.end₂ v = FM.end₁ u).erase u
  set S₂ : Finset α := (Finset.univ.filter fun v : α => FM.end₁ v = FM.end₂ u ∨ FM.end₂ v = FM.end₂ u).erase u
  have hu1 : u ∈ Finset.univ.filter fun v : α => FM.end₁ v = FM.end₁ u ∨ FM.end₂ v = FM.end₁ u := by simp
  have hu2 : u ∈ Finset.univ.filter fun v : α => FM.end₁ v = FM.end₂ u ∨ FM.end₂ v = FM.end₂ u := by simp
  have hS1_card : S₁.card + 1 = FM.deg (FM.end₁ u) := by
    have hpos : 1 ≤ (Finset.univ.filter fun v : α => FM.end₁ v = FM.end₁ u ∨ FM.end₂ v = FM.end₁ u).card :=
      Finset.card_pos.mpr ⟨u, hu1⟩
    change ((Finset.univ.filter fun v : α => FM.end₁ v = FM.end₁ u ∨ FM.end₂ v = FM.end₁ u).erase u).card + 1 =
      (Finset.univ.filter fun v : α => FM.end₁ v = FM.end₁ u ∨ FM.end₂ v = FM.end₁ u).card
    rw [Finset.card_erase_of_mem hu1]; omega
  have hS2_card : S₂.card + 1 = FM.deg (FM.end₂ u) := by
    have hpos : 1 ≤ (Finset.univ.filter fun v : α => FM.end₁ v = FM.end₂ u ∨ FM.end₂ v = FM.end₂ u).card :=
      Finset.card_pos.mpr ⟨u, hu2⟩
    change ((Finset.univ.filter fun v : α => FM.end₁ v = FM.end₂ u ∨ FM.end₂ v = FM.end₂ u).erase u).card + 1 =
      (Finset.univ.filter fun v : α => FM.end₁ v = FM.end₂ u ∨ FM.end₂ v = FM.end₂ u).card
    rw [Finset.card_erase_of_mem hu2]; omega
  have hN_sub : Finset.univ.filter (H.Adj u) ⊆ S₁ ∪ S₂ := by
    intro v hv
    have huv : H.Adj u v := (Finset.mem_filter.mp hv).2
    obtain ⟨w, hwu, hwv⟩ := (adj_iff_exists_rootInc huv.ne).mp huv
    rcases (cf_rootMGraph_inc_iff hclaw hclosed u w).mp hwu with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huv.ne.symm,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, (cf_rootMGraph_inc_iff hclaw hclosed v _).mp hwv⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨huv.ne.symm,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, (cf_rootMGraph_inc_iff hclaw hclosed v _).mp hwv⟩⟩)
  have hle_deg := cf_vertexConnectivity_le_deg H u
  have hcard_le : (Finset.univ.filter (H.Adj u)).card ≤ S₁.card + S₂.card :=
    le_trans (Finset.card_le_card hN_sub) (Finset.card_union_le S₁ S₂)
  omega

/-- **Essential `κ`-Edge-Connectivity of `cf_rootMGraph H`**: if both `A` and `Aᶜ` contain an edge,
then `vertexConnectivity H ≤ FM.cutSize A`. -/
private lemma cf_rootMGraph_essential_edgeConn {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    (A : Finset (Finset α ⊕ α))
    (hA : ∃ u₁ : α, (cf_rootMGraph H hclaw hclosed).end₁ u₁ ∈ A ∧
      (cf_rootMGraph H hclaw hclosed).end₂ u₁ ∈ A)
    (hB : ∃ u₂ : α, (cf_rootMGraph H hclaw hclosed).end₁ u₂ ∉ A ∧
      (cf_rootMGraph H hclaw hclosed).end₂ u₂ ∉ A) :
    vertexConnectivity H ≤ (cf_rootMGraph H hclaw hclosed).cutSize A := by
  set FM := cf_rootMGraph H hclaw hclosed
  obtain ⟨u₁, hu1_1, hu1_2⟩ := hA
  obtain ⟨u₂, hu2_1, hu2_2⟩ := hB
  have hne12 : u₁ ≠ u₂ := fun h => hu2_1 (h ▸ hu1_1)
  have : Nontrivial α := ⟨⟨u₁, u₂, hne12⟩⟩
  let S : Finset α := Finset.univ.filter fun e : α =>
    (FM.end₁ e ∈ A ∧ FM.end₂ e ∉ A) ∨ (FM.end₁ e ∉ A ∧ FM.end₂ e ∈ A)
  have hu1S : u₁ ∈ ((S : Finset α) : Set α)ᶜ := by simp [S, hu1_1, hu1_2]
  have hu2S : u₂ ∈ ((S : Finset α) : Set α)ᶜ := by simp [S, hu2_1, hu2_2]
  refine vertexConnectivity_le_of_not_connected_compl (S := S) ?_
  intro hconn
  obtain ⟨walk⟩ := hconn ⟨u₁, hu1S⟩ ⟨u₂, hu2S⟩
  have hcross : ∀ {a b : ↥((S : Finset α) : Set α)ᶜ} (q : (H.induce ((S : Finset α) : Set α)ᶜ).Walk a b),
      (FM.end₁ a.1 ∈ A ∧ FM.end₂ a.1 ∈ A) → ¬(FM.end₁ b.1 ∈ A ∧ FM.end₂ b.1 ∈ A) →
      ∃ x y : ↥((S : Finset α) : Set α)ᶜ, H.Adj x.1 y.1 ∧
        (FM.end₁ x.1 ∈ A ∧ FM.end₂ x.1 ∈ A) ∧ ¬(FM.end₁ y.1 ∈ A ∧ FM.end₂ y.1 ∈ A) := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons a c b hadj rest ih =>
      intro ha hb
      by_cases hc : FM.end₁ c.1 ∈ A ∧ FM.end₂ c.1 ∈ A
      · exact ih hc hb
      · exact ⟨a, c, hadj, ha, hc⟩
  obtain ⟨x, y, hxy, hxA, hnyA⟩ := hcross walk ⟨hu1_1, hu1_2⟩ (fun h => hu2_1 h.1)
  have hy_out : FM.end₁ y.1 ∉ A ∧ FM.end₂ y.1 ∉ A := by
    have hynotS : y.1 ∉ S := y.2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hynotS
    by_cases h1 : FM.end₁ y.1 ∈ A
    · by_cases h2 : FM.end₂ y.1 ∈ A
      · exact (hnyA ⟨h1, h2⟩).elim
      · exact (hynotS.1 ⟨h1, h2⟩).elim
    · by_cases h2 : FM.end₂ y.1 ∈ A
      · exact (hynotS.2 ⟨h1, h2⟩).elim
      · exact ⟨h1, h2⟩
  obtain ⟨w, hwx, hwy⟩ := (adj_iff_exists_rootInc hxy.ne).mp hxy
  have hwA : w ∈ A := by
    rcases (cf_rootMGraph_inc_iff hclaw hclosed x.1 w).mp hwx with rfl | rfl
    · exact hxA.1
    · exact hxA.2
  have hw_notA : w ∉ A := by
    rcases (cf_rootMGraph_inc_iff hclaw hclosed y.1 w).mp hwy with rfl | rfl
    · exact hy_out.1
    · exact hy_out.2
  exact hw_notA hwA

/-- If `cf_rootMGraph H` is a star (all `H`-vertices share one root vertex), `H` is complete and
hence Hamiltonian (for `3 ≤ Fintype.card α`). -/
private lemma cf_isHamiltonian_of_rootStar {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hcard : 3 ≤ Fintype.card α)
    (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    (hstar : ∃ w : Finset α ⊕ α, ∀ u : α, (cf_rootMGraph H hclaw hclosed).inc u w) :
    H.IsHamiltonian := by
  obtain ⟨w, hw⟩ := hstar
  have hcomp : completeGraph α ≤ H := fun x y hxy =>
    (adj_iff_exists_rootInc hxy).mpr
      ⟨w, (cf_rootMGraph_inc_iff hclaw hclosed x w).mpr (hw x),
          (cf_rootMGraph_inc_iff hclaw hclosed y w).mpr (hw y)⟩
  exact (isHamiltonian_top hcard).mono hcomp

/-- **Harary–Nash-Williams Dominating Closed Trail Builder**: any closed trail `T` in
`cf_rootMGraph H` of length `≥ 2` whose visited vertices dominate every `u : α` yields
`H.IsHamiltonian`. -/
private lemma cf_isHamiltonian_of_domTrail {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hcard : 3 ≤ Fintype.card α)
    (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    {D : Finset α} (T : MClosedTrail (cf_rootMGraph H hclaw hclosed) D)
    (hL2 : 2 ≤ T.steps.length)
    (hdom : ∀ u : α, ∃ i : Fin T.steps.length, rootInc H u T.steps[i.1].1) :
    H.IsHamiltonian := by
  classical
  let L := T.steps.length
  have hLpos : 0 < L := by omega
  let nextIdx (i : Fin L) : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩
  let a (i : Fin L) : α := T.steps[i.1].2
  let w (i : Fin L) : Finset α ⊕ α := T.steps[i.1].1
  have ha_inj : Function.Injective a := fun i j hij => by
    have h := (List.nodup_iff_injective_getElem.mp T.nodup_edges)
      (a₁ := ⟨i.1, by simp only [List.length_map]; exact i.2⟩)
      (a₂ := ⟨j.1, by simp only [List.length_map]; exact j.2⟩) (by simpa [a] using hij)
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have ha_inc1 : ∀ i : Fin L, rootInc H (a i) (w i) := fun i => by
    have hv := T.valid_step i
    exact (cf_rootMGraph_inc_iff hclaw hclosed (a i) (w i)).mpr (by
      rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1])
  have ha_inc2 : ∀ i : Fin L, rootInc H (a i) (w (nextIdx i)) := fun i => by
    have hv := T.valid_step i
    exact (cf_rootMGraph_inc_iff hclaw hclosed (a i) (w (nextIdx i))).mpr (by
      rcases hv with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr h2; exact Or.inl h2])
  let A : Finset α := Finset.univ.image a
  let owner (u : α) : Fin L := (hdom u).choose
  have howner_inc : ∀ u : α, rootInc H u (w (owner u)) := fun u => (hdom u).choose_spec
  let B (i : Fin L) : List α := (Finset.univ.filter (fun u : α => u ∉ A ∧ owner u = i)).toList
  have hmem_B : ∀ (i : Fin L) (u : α), u ∈ B i ↔ u ∉ A ∧ owner u = i := fun i u => by simp [B]
  let seg (i : Fin L) : List α := B i ++ [a i]
  let Hcyc : List α := (List.finRange L).flatMap seg
  have hseg_inc : ∀ (i : Fin L) (u : α), u ∈ seg i → rootInc H u (w i) := by
    intro i u hu
    rcases List.mem_append.mp hu with huB | huA
    · have ⟨_, hown⟩ := (hmem_B i u).mp huB
      exact hown ▸ howner_inc u
    · rw [List.mem_singleton.mp huA]; exact ha_inc1 i
  have hHnd : Hcyc.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨Finset.nodup_toList _, List.nodup_singleton (a i), fun u hu v hv => ?_⟩
      rw [List.mem_singleton.mp hv]; intro heq; subst heq
      exact ((hmem_B i (a i)).mp hu).1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · refine (List.nodup_finRange L).imp_of_mem (fun {i j} _ _ hij => ?_)
      change List.Disjoint (seg i) (seg j)
      rw [List.disjoint_left]
      intro u hui huj
      rcases List.mem_append.mp hui with h1 | h1 <;> rcases List.mem_append.mp huj with h2 | h2
      · exact hij (((hmem_B i u).mp h1).2.symm.trans ((hmem_B j u).mp h2).2)
      · rw [List.mem_singleton.mp h2] at h1
        exact ((hmem_B i (a j)).mp h1).1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      · rw [List.mem_singleton.mp h1] at h2
        exact ((hmem_B j (a i)).mp h2).1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      · exact hij (ha_inj ((List.mem_singleton.mp h1).symm.trans (List.mem_singleton.mp h2)))
  have hHcov : ∀ u : α, u ∈ Hcyc := by
    intro u
    rw [List.mem_flatMap]
    by_cases huA : u ∈ A
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huA
      exact ⟨i, List.mem_finRange i, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · exact ⟨owner u, List.mem_finRange _, List.mem_append_left _ ((hmem_B (owner u) u).mpr ⟨huA, rfl⟩)⟩
  have hseg_ne : ∀ i : Fin L, seg i ≠ [] := fun i =>
    List.append_ne_nil_of_right_ne_nil (B i) (List.cons_ne_nil (a i) [])
  have hseg_ch : ∀ i : Fin L, (seg i).IsChain H.Adj := by
    intro i
    have hnd_i : (seg i).Nodup := (List.nodup_flatMap.mp hHnd).1 i (List.mem_finRange i)
    have hclique_chain : ∀ (M : List α), M.Nodup → (∀ u ∈ M, rootInc H u (w i)) → M.IsChain H.Adj := by
      intro M
      induction M with
      | nil => intro _ _; simp
      | cons x t ih =>
        intro hndM hincM
        cases t with
        | nil => simp
        | cons y rest =>
          rw [List.isChain_cons_cons]
          have hxy : x ≠ y := fun h => (List.nodup_cons.mp hndM).1 (h ▸ List.mem_cons_self ..)
          exact ⟨(adj_iff_exists_rootInc hxy).mpr ⟨w i, hincM x (by simp), hincM y (by simp)⟩,
            ih (List.nodup_cons.mp hndM).2 (fun u hu => hincM u (List.mem_cons_of_mem x hu))⟩
    exact hclique_chain (seg i) hnd_i (hseg_inc i)
  have hHch_gen : ∀ (d : ℕ) (hd : d ≤ L),
      let k := L - d
      let Ts := ((List.finRange L).drop k).flatMap seg
      Ts.IsChain H.Adj ∧ (∀ (hk : k < L) (hTs : Ts ≠ []), rootInc H (Ts.head hTs) (w ⟨k, hk⟩)) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hnil : (List.finRange L).drop L = [] := List.drop_eq_nil_iff.mpr (by simp)
      simp [hnil]
    | succ d ih =>
      intro hd
      set k := L - (d + 1)
      have hkL : k < L := by omega
      have hk1 : k + 1 = L - d := by omega
      obtain ⟨hch_next, hhead_next⟩ := ih (by omega)
      rw [← hk1] at hch_next hhead_next
      have hdrop : (List.finRange L).drop k = ⟨k, hkL⟩ :: (List.finRange L).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hkL])]; simp
      have hT_eq : ((List.finRange L).drop k).flatMap seg =
          seg ⟨k, hkL⟩ ++ ((List.finRange L).drop (k + 1)).flatMap seg := by
        rw [hdrop, List.flatMap_cons]
      have hhd : ∀ (hTs : ((List.finRange L).drop k).flatMap seg ≠ []),
          rootInc H ((((List.finRange L).drop k).flatMap seg).head hTs) (w ⟨k, hkL⟩) := by
        intro hTs
        have h1 : (((List.finRange L).drop k).flatMap seg).head hTs =
            (seg ⟨k, hkL⟩).head (hseg_ne ⟨k, hkL⟩) := by
          simp only [hT_eq]; exact List.head_append_of_ne_nil (hseg_ne ⟨k, hkL⟩)
        rw [h1]; exact hseg_inc ⟨k, hkL⟩ _ (List.head_mem (hseg_ne ⟨k, hkL⟩))
      refine ⟨?_, fun _ hTs => hhd hTs⟩
      rw [hT_eq, List.isChain_append]
      refine ⟨hseg_ch ⟨k, hkL⟩, hch_next, fun x hx y hy => ?_⟩
      have hlast_seg : (seg ⟨k, hkL⟩).getLast (hseg_ne ⟨k, hkL⟩) = a ⟨k, hkL⟩ := by simp [seg]
      rw [Option.mem_def, List.getLast?_eq_some_getLast (hseg_ne ⟨k, hkL⟩), hlast_seg] at hx
      have hxEq : x = a ⟨k, hkL⟩ := (Option.some.inj hx).symm
      by_cases hk1L : k + 1 < L
      · have hTnext_ne : ((List.finRange L).drop (k + 1)).flatMap seg ≠ [] := by
          intro h
          have hmem : ⟨k + 1, hk1L⟩ ∈ (List.finRange L).drop (k + 1) := by
            rw [List.drop_eq_getElem_cons (by simp [hk1L])]; simp
          have : a ⟨k + 1, hk1L⟩ ∈ ((List.finRange L).drop (k + 1)).flatMap seg :=
            List.mem_flatMap.mpr ⟨⟨k + 1, hk1L⟩, hmem, List.mem_append_right _ (List.mem_singleton_self _)⟩
          simp [h] at this
        rw [Option.mem_def, List.head?_eq_some_head hTnext_ne] at hy
        have hyEq : y = (((List.finRange L).drop (k + 1)).flatMap seg).head hTnext_ne :=
          (Option.some.inj hy).symm
        have hinc_y : rootInc H y (w ⟨k + 1, hk1L⟩) := hyEq ▸ hhead_next hk1L hTnext_ne
        have hnxt : nextIdx ⟨k, hkL⟩ = ⟨k + 1, hk1L⟩ := Fin.ext (Nat.mod_eq_of_lt hk1L)
        have hinc_x : rootInc H x (w ⟨k + 1, hk1L⟩) := by
          rw [hxEq, ← hnxt]; exact ha_inc2 ⟨k, hkL⟩
        have hxy_ne : x ≠ y := by
          have hnd_sub : (seg ⟨k, hkL⟩ ++ ((List.finRange L).drop (k + 1)).flatMap seg).Nodup := by
            rw [← hT_eq]
            have hsplit : Hcyc = ((List.finRange L).take k).flatMap seg ++
                ((List.finRange L).drop k).flatMap seg := by
              dsimp [Hcyc]; rw [← List.flatMap_append, List.take_append_drop]
            exact (List.nodup_append.mp (hsplit ▸ hHnd)).2.1
          exact (List.nodup_append.mp hnd_sub).2.2 x (hxEq ▸ List.mem_append_right _ (List.mem_singleton_self _))
            y (hyEq ▸ List.head_mem hTnext_ne)
        exact (adj_iff_exists_rootInc hxy_ne).mpr ⟨w ⟨k + 1, hk1L⟩, hinc_x, hinc_y⟩
      · have hnil : (List.finRange L).drop (k + 1) = [] := List.drop_eq_nil_iff.mpr (by simp; omega)
        simp [hnil] at hy
  have hHch : Hcyc.IsChain H.Adj := by simpa [Hcyc, Nat.sub_self] using (hHch_gen L le_rfl).1
  have hHne : Hcyc ≠ [] := by
    intro h; have : a ⟨0, hLpos⟩ ∈ Hcyc := hHcov (a ⟨0, hLpos⟩); simp [h] at this
  have hHclose : H.Adj (Hcyc.getLast hHne) (Hcyc.head hHne) := by
    have hhead_inc : rootInc H (Hcyc.head hHne) (w ⟨0, hLpos⟩) := by
      have := (hHch_gen L le_rfl).2 (by omega) (by simpa [Hcyc] using hHne)
      simpa [Hcyc, Nat.sub_self] using this
    have hlast_eq : Hcyc.getLast hHne = a ⟨L - 1, by omega⟩ := by
      have hfr : List.finRange L = (List.finRange L).take (L - 1) ++ [⟨L - 1, by omega⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 _
          by_cases hlt : i < L - 1
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · have hiEq : i = L - 1 := by simp at hi1; omega
            rw [List.getElem_append_right (by simp; omega)]; simp [hiEq]
      have hH_snoc : Hcyc = ((List.finRange L).take (L - 1)).flatMap seg ++ seg ⟨L - 1, by omega⟩ := by
        change (List.finRange L).flatMap seg = _
        conv_lhs => rw [hfr]
        rw [List.flatMap_append, List.flatMap_singleton]
      have hlast1 : Hcyc.getLast hHne = (seg ⟨L - 1, by omega⟩).getLast (hseg_ne ⟨L - 1, by omega⟩) := by
        simp only [hH_snoc]; exact List.getLast_append_of_ne_nil _ (hseg_ne ⟨L - 1, by omega⟩)
      rw [hlast1]; simp [seg]
    have hlast_inc : rootInc H (Hcyc.getLast hHne) (w ⟨0, hLpos⟩) := by
      rw [hlast_eq]
      have hnxt : nextIdx ⟨L - 1, by omega⟩ = ⟨0, hLpos⟩ :=
        Fin.ext (by dsimp [nextIdx]; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
      rw [← hnxt]; exact ha_inc2 ⟨L - 1, by omega⟩
    have hne_end : Hcyc.getLast hHne ≠ Hcyc.head hHne := by
      have hlen2 : 2 ≤ Hcyc.length := by
        have h1 : a ⟨0, hLpos⟩ ∈ Hcyc := hHcov _
        have h2 : a ⟨1, by omega⟩ ∈ Hcyc := hHcov _
        have hne01 : a ⟨0, hLpos⟩ ≠ a ⟨1, by omega⟩ := fun h => by
          have := congrArg Fin.val (ha_inj h); dsimp at this; omega
        cases hH : Hcyc with
        | nil => exact (hHne hH).elim
        | cons x t =>
          cases t with
          | nil => rw [hH] at h1 h2; simp at h1 h2; exact (hne01 (h1.trans h2.symm)).elim
          | cons _ _ => simp
      rw [List.getLast_eq_getElem hHne, List.head_eq_getElem_zero hHne]
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hHnd)
        (a₁ := ⟨Hcyc.length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) heq
      have hval := congrArg Fin.val this; dsimp at hval; omega
    exact (adj_iff_exists_rootInc hne_end).mpr ⟨w ⟨0, hLpos⟩, hlast_inc, hhead_inc⟩
  exact isHamiltonian_of_cycleList hcard Hcyc hHne hHnd hHch hHcov hHclose

/-- **Core Multigraph `F₂` Bundle**: packages the deleted-leaf / suppressed-deg-2 multigraph `F₂`
associated with a closed claw-free `H` (`4 ≤ k ≤ κ(H)`, `rootGraph H` not a star), together with
all degree, cut-lifting, path-bound, and Harary–Nash-Williams lifting properties! -/
private structure CoreF2 {α : Type u} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v) (k : ℕ) where
  V₂ : Type u
  E₂ : Type u
  [finV : Fintype V₂]
  [decV : DecidableEq V₂]
  [finE : Fintype E₂]
  [decE : DecidableEq E₂]
  M : MGraph V₂ E₂
  card_ge_two : 2 ≤ Fintype.card V₂
  min_deg : ∀ v : V₂, 3 ≤ M.deg v
  edge_deg_sum : ∀ e : E₂, k + 2 ≤ M.deg (M.end₁ e) + M.deg (M.end₂ e)
  cut_ge : ∀ A : Finset V₂,
    (A.Nonempty → A ≠ Finset.univ → 3 ≤ M.cutSize A) ∧
    (2 ≤ A.card → (∃ e : E₂, M.end₁ e ∉ A ∧ M.end₂ e ∉ A) → min k 6 ≤ M.cutSize A)
  no_path : ∀ m : ℕ, IsPkFree H m → M.NoSimplePath (m + 1)
  lift_ham : M.Supereulerian → H.IsHamiltonian

attribute [instance] CoreF2.finV CoreF2.decV CoreF2.finE CoreF2.decE

/-- Construct `CoreF2 H hclaw hclosed k` whenever `4 ≤ k ≤ vertexConnectivity H` and `rootGraph H`
is not a star. -/
private noncomputable def cf_buildCoreF2 {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    (k : ℕ) (hk4 : 4 ≤ k) (hk : k ≤ vertexConnectivity H)
    (hnotStar : ∀ w : Finset α ⊕ α, ∃ u : α, ¬(cf_rootMGraph H hclaw hclosed).inc u w) :
    CoreF2 H hclaw hclosed k := by
  classical
  set FM := cf_rootMGraph H hclaw hclosed
  have hcardH : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := H) (by omega)
  have hFM_sum : ∀ u : α, k + 2 ≤ FM.deg (FM.end₁ u) + FM.deg (FM.end₂ u) := fun u =>
    le_trans (by omega) (cf_rootMGraph_edge_deg_sum hclaw hclosed u)
  -- Helper: other endpoint of `u` opposite `w`.
  let other (u : α) (w : Finset α ⊕ α) : Finset α ⊕ α :=
    if FM.end₁ u = w then FM.end₂ u else FM.end₁ u
  have hother_ne : ∀ u w, FM.inc u w → other u w ≠ w := by
    intro u w hinc; dsimp only [other]
    rcases hinc with h1 | h2
    · simp only [h1, ↓reduceIte]; rw [← h1]; exact (FM.ne u).symm
    · have h1ne : FM.end₁ u ≠ w := fun h => FM.ne u (h.trans h2.symm)
      simp only [h1ne, ↓reduceIte]; exact h1ne
  have hother_inc : ∀ u w, FM.inc u w → FM.inc u (other u w) := by
    intro u w hinc; dsimp only [other]
    rcases hinc with h1 | h2
    · simp only [h1, ↓reduceIte]; exact Or.inr rfl
    · have h1ne : FM.end₁ u ≠ w := fun h => FM.ne u (h.trans h2.symm)
      simp only [h1ne, ↓reduceIte]; exact Or.inl rfl
  have hother_sum : ∀ u w, FM.inc u w → k + 2 ≤ FM.deg w + FM.deg (other u w) := by
    intro u w hinc; dsimp only [other]
    rcases hinc with h1 | h2
    · simp only [h1, ↓reduceIte]; rw [← h1]; exact hFM_sum u
    · have h1ne : FM.end₁ u ≠ w := fun h => FM.ne u (h.trans h2.symm)
      simp only [h1ne, ↓reduceIte]; have := hFM_sum u; rw [← h2]; omega
  -- **Pendant Vertex High Degree Lemma**: if `w` has a deg-1 neighbor in `FM`, `w` has `≥ k` non-leaf incident edges.
  let degF1 (w : Finset α ⊕ α) : ℕ :=
    (Finset.univ.filter fun u : α => FM.inc u w ∧ 2 ≤ FM.deg (other u w)).card
  have hpendant : ∀ w : Finset α ⊕ α,
      (∃ u : α, FM.inc u w ∧ FM.deg (other u w) = 1) → k ≤ degF1 w := by
    intro w ⟨u₀, hu0w, hu0_deg1⟩
    let L : Finset (Finset α ⊕ α) :=
      Finset.univ.filter fun z => FM.deg z = 1 ∧ ∃ u : α, FM.inc u w ∧ other u w = z
    let A : Finset (Finset α ⊕ α) := insert w L
    have hA_edge : ∃ u : α, FM.end₁ u ∈ A ∧ FM.end₂ u ∈ A := by
      have hoA : other u₀ w ∈ A := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu0_deg1, u₀, hu0w, rfl⟩)
      have hwA : w ∈ A := Finset.mem_insert_self w L
      refine ⟨u₀, ?_, ?_⟩
      · rcases hu0w with h1 | h2
        · exact h1 ▸ hwA
        · have h1ne : FM.end₁ u₀ ≠ w := fun h => FM.ne u₀ (h.trans h2.symm)
          have : other u₀ w = FM.end₁ u₀ := by simp [other, h1ne]
          exact this ▸ hoA
      · rcases hu0w with h1 | h2
        · have : other u₀ w = FM.end₂ u₀ := by simp [other, h1]
          exact this ▸ hoA
        · exact h2 ▸ hwA
    have hL_only : ∀ z ∈ L, ∀ u : α, FM.inc u z → FM.inc u w := by
      intro z hz u huz
      obtain ⟨hz1, u', hu'w, hu'z⟩ := (Finset.mem_filter.mp hz).2
      have hu'z_inc : FM.inc u' z := hu'z ▸ hother_inc u' w hu'w
      have huniq : u = u' := by
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp hz1
        have h1 : u ∈ Finset.univ.filter fun e' : α => FM.end₁ e' = z ∨ FM.end₂ e' = z :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
        have h2 : u' ∈ Finset.univ.filter fun e' : α => FM.end₁ e' = z ∨ FM.end₂ e' = z :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'z_inc⟩
        rw [he, Finset.mem_singleton] at h1 h2
        exact h1.trans h2.symm
      exact huniq ▸ hu'w
    have hB_edge : ∃ u : α, FM.end₁ u ∉ A ∧ FM.end₂ u ∉ A := by
      obtain ⟨u₁, hu1⟩ := hnotStar w
      refine ⟨u₁, ?_, ?_⟩
      · intro h1; rcases Finset.mem_insert.mp h1 with h1w | h1L
        · exact hu1 (Or.inl h1w)
        · exact hu1 (hL_only _ h1L u₁ (Or.inl rfl))
      · intro h2; rcases Finset.mem_insert.mp h2 with h2w | h2L
        · exact hu1 (Or.inr h2w)
        · exact hu1 (hL_only _ h2L u₁ (Or.inr rfl))
    have hcut_eq : FM.cutSize A = degF1 w := by
      unfold MGraph.cutSize
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hcr
        have huw : FM.inc u w := by
          rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
          · rcases Finset.mem_insert.mp h1 with rfl | h1L
            · exact Or.inl rfl
            · exact hL_only _ h1L u (Or.inl rfl)
          · rcases Finset.mem_insert.mp h2 with rfl | h2L
            · exact Or.inr rfl
            · exact hL_only _ h2L u (Or.inr rfl)
        refine ⟨huw, ?_⟩
        have ho_notA : other u w ∉ A := by
          dsimp only [other]
          rcases huw with h1 | h2
          · simp only [h1, ↓reduceIte]
            rcases hcr with ⟨_, h2not⟩ | ⟨h1not, _⟩
            · exact h2not
            · exact (h1not (h1 ▸ Finset.mem_insert_self w L)).elim
          · have h1ne : FM.end₁ u ≠ w := fun h => FM.ne u (h.trans h2.symm)
            simp only [h1ne, ↓reduceIte]
            rcases hcr with ⟨_, h2not⟩ | ⟨h1not, _⟩
            · exact (h2not (h2 ▸ Finset.mem_insert_self w L)).elim
            · exact h1not
        have hpos : 1 ≤ FM.deg (other u w) :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother_inc u w huw⟩⟩
        have hne1 : FM.deg (other u w) ≠ 1 := fun h1 =>
          ho_notA (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, u, huw, rfl⟩))
        omega
      · rintro ⟨huw, hge2⟩
        have ho_notA : other u w ∉ A := by
          intro hmem; rcases Finset.mem_insert.mp hmem with heq | hL
          · exact hother_ne u w huw heq
          · have h1 := (Finset.mem_filter.mp hL).2.1; omega
        rcases huw with h1 | h2
        · left; refine ⟨h1 ▸ Finset.mem_insert_self w L, ?_⟩
          have : other u w = FM.end₂ u := by simp [other, h1]
          rwa [← this]
        · right; refine ⟨?_, h2 ▸ Finset.mem_insert_self w L⟩
          have h1ne : FM.end₁ u ≠ w := fun h => FM.ne u (h.trans h2.symm)
          have : other u w = FM.end₁ u := by simp [other, h1ne]
          rwa [← this]
    have hkc : vertexConnectivity H ≤ FM.cutSize A :=
      cf_rootMGraph_essential_edgeConn hclaw hclosed A hA_edge hB_edge
    omega
  have hdegF1_ge : ∀ w : Finset α ⊕ α, 3 ≤ FM.deg w → 3 ≤ degF1 w := by
    intro w hw3
    by_cases hleaf : ∃ u : α, FM.inc u w ∧ FM.deg (other u w) = 1
    · have := hpendant w hleaf; omega
    · push Not at hleaf
      have heq : degF1 w = FM.deg w := by
        unfold degF1 MGraph.deg MGraph.degIn
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.1
        · intro huw
          refine ⟨huw, ?_⟩
          change 2 ≤ FM.deg (other u w)
          have hpos : 1 ≤ FM.deg (other u w) :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother_inc u w huw⟩⟩
          have hne1 := hleaf u huw
          omega
      omega
  have hdegF1_ge_of_deg2 : ∀ w : Finset α ⊕ α, 2 ≤ FM.deg w → 2 ≤ degF1 w := by
    intro w hw2
    by_cases hw3 : 3 ≤ FM.deg w
    · have := hdegF1_ge w hw3; omega
    · have hw_eq2 : FM.deg w = 2 := by omega
      have hno_leaf : ∀ u : α, FM.inc u w → 2 ≤ FM.deg (other u w) := by
        intro u huw
        have := hother_sum u w huw
        omega
      have heq : degF1 w = FM.deg w := by
        unfold degF1 MGraph.deg MGraph.degIn
        congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, hno_leaf u h⟩⟩
      omega
  -- Every degree-2 vertex `z` in `FM` has two distinct incident edges `u₁, u₂` whose other endpoints have `FM.deg ≥ k ≥ 4 ≥ 3`!
  have hdeg2_pair : ∀ z : Finset α ⊕ α, FM.deg z = 2 →
      ∃ u₁ u₂ : α, u₁ ≠ u₂ ∧
        (∀ u : α, FM.inc u z ↔ u = u₁ ∨ u = u₂) ∧
        other u₁ z ≠ other u₂ z ∧
        k ≤ FM.deg (other u₁ z) ∧ k ≤ FM.deg (other u₂ z) := by
    intro z hz2
    obtain ⟨u₁, u₂, hne12, hpair⟩ := Finset.card_eq_two.mp hz2
    have hiff : ∀ u : α, FM.inc u z ↔ u = u₁ ∨ u = u₂ := by
      intro u
      have hmem : u ∈ (Finset.univ.filter fun e : α => FM.end₁ e = z ∨ FM.end₂ e = z) ↔ u ∈ ({u₁, u₂} : Finset α) := by
        rw [hpair]
      simpa [MGraph.inc] using hmem
    have h1z : FM.inc u₁ z := (hiff u₁).mpr (Or.inl rfl)
    have h2z : FM.inc u₂ z := (hiff u₂).mpr (Or.inr rfl)
    have hne_oth : other u₁ z ≠ other u₂ z := by
      intro heq
      have hse : FM.sameEnds u₁ u₂ := by
        dsimp only [other] at heq
        rcases h1z with p1 | p1 <;> rcases h2z with p2 | p2
        · simp only [p1, p2, ↓reduceIte] at heq; exact Or.inl ⟨p1.trans p2.symm, heq⟩
        · have h2ne : FM.end₁ u₂ ≠ z := fun h => FM.ne u₂ (h.trans p2.symm)
          simp only [p1, h2ne, ↓reduceIte] at heq; exact Or.inr ⟨p1.trans p2.symm, heq⟩
        · have h1ne : FM.end₁ u₁ ≠ z := fun h => FM.ne u₁ (h.trans p1.symm)
          simp only [h1ne, p2, ↓reduceIte] at heq; exact Or.inr ⟨heq, p1.trans p2.symm⟩
        · have h1ne : FM.end₁ u₁ ≠ z := fun h => FM.ne u₁ (h.trans p1.symm)
          have h2ne : FM.end₁ u₂ ≠ z := fun h => FM.ne u₂ (h.trans p2.symm)
          simp only [h1ne, h2ne, ↓reduceIte] at heq; exact Or.inl ⟨heq, p1.trans p2.symm⟩
      exact hne12 (cf_rootMGraph_simple hclaw hclosed hse)
    have hd1 : k ≤ FM.deg (other u₁ z) := by have := hother_sum u₁ z h1z; omega
    have hd2 : k ≤ FM.deg (other u₂ z) := by have := hother_sum u₂ z h2z; omega
    exact ⟨u₁, u₂, hne12, hiff, hne_oth, hd1, hd2⟩
  -- Define `V₂` and `E₂` and `M₂ : MGraph V₂ E₂`!
  let V₂ := {w : Finset α ⊕ α // 3 ≤ FM.deg w}
  let E₂ := {u : α // 3 ≤ FM.deg (FM.end₁ u) ∧ 3 ≤ FM.deg (FM.end₂ u)} ⊕
    {z : Finset α ⊕ α // FM.deg z = 2}
  let zEdge1 (z : {z : Finset α ⊕ α // FM.deg z = 2}) : α := (hdeg2_pair z.1 z.2).choose
  let zEdge2 (z : {z : Finset α ⊕ α // FM.deg z = 2}) : α := (hdeg2_pair z.1 z.2).choose_spec.choose
  have hzSpec : ∀ z : {z : Finset α ⊕ α // FM.deg z = 2},
      zEdge1 z ≠ zEdge2 z ∧
      (∀ u : α, FM.inc u z.1 ↔ u = zEdge1 z ∨ u = zEdge2 z) ∧
      other (zEdge1 z) z.1 ≠ other (zEdge2 z) z.1 ∧
      k ≤ FM.deg (other (zEdge1 z) z.1) ∧ k ≤ FM.deg (other (zEdge2 z) z.1) :=
    fun z => (hdeg2_pair z.1 z.2).choose_spec.choose_spec
  let M₂ : MGraph V₂ E₂ :=
    { end₁ := fun e => match e with
        | Sum.inl u => ⟨FM.end₁ u.1, u.2.1⟩
        | Sum.inr z => ⟨other (zEdge1 z) z.1, by have := (hzSpec z).2.2.2.1; omega⟩
      end₂ := fun e => match e with
        | Sum.inl u => ⟨FM.end₂ u.1, u.2.2⟩
        | Sum.inr z => ⟨other (zEdge2 z) z.1, by have := (hzSpec z).2.2.2.2; omega⟩
      ne := fun e => by
        cases e with
        | inl u => exact fun h => FM.ne u.1 (congrArg Subtype.val h)
        | inr z => exact fun h => (hzSpec z).2.2.1 (congrArg Subtype.val h) }
  -- Prove `M₂.deg v = degF1 v.1` for every `v : V₂`!
  have hdeg_M2 : ∀ v : V₂, M₂.deg v = degF1 v.1 := by
    intro v
    unfold MGraph.deg MGraph.degIn degF1
    refine Finset.card_bij (fun e he =>
      match e with
      | Sum.inl u => u.1
      | Sum.inr z => if other (zEdge1 z) z.1 = v.1 then zEdge1 z else zEdge2 z) ?_ ?_ ?_
    · intro e he
      have hinc := (Finset.mem_filter.mp he).2
      cases e with
      | inl u =>
        have h1 : FM.inc u.1 v.1 := by
          rcases hinc with h1 | h2
          · exact Or.inl (congrArg Subtype.val h1)
          · exact Or.inr (congrArg Subtype.val h2)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
        dsimp only [other]
        rcases h1 with p | p
        · simp only [p, ↓reduceIte]; have := u.2.2; omega
        · have hne : FM.end₁ u.1 ≠ v.1 := fun h => FM.ne u.1 (h.trans p.symm)
          simp only [hne, ↓reduceIte]; have := u.2.1; omega
      | inr z =>
        dsimp only [M₂] at hinc
        by_cases h1 : other (zEdge1 z) z.1 = v.1
        · simp only [h1, ↓reduceIte]
          have hinc1 : FM.inc (zEdge1 z) z.1 := ((hzSpec z).2.1 _).mpr (Or.inl rfl)
          have hinc_v : FM.inc (zEdge1 z) v.1 := h1 ▸ hother_inc (zEdge1 z) z.1 hinc1
          have ho_eq : other (zEdge1 z) v.1 = z.1 := by
            have hzv : z.1 ≠ v.1 := fun h => by have := v.2; rw [← h, z.2] at this; omega
            dsimp only [other] at h1 ⊢
            rcases hinc1 with p | p
            · simp only [p, ↓reduceIte, hzv]
            · have hne : FM.end₁ (zEdge1 z) ≠ z.1 := fun h => FM.ne (zEdge1 z) (h.trans p.symm)
              simp only [hne, ↓reduceIte] at h1
              simp only [h1, ↓reduceIte, p]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc_v, by rw [ho_eq, z.2]⟩
        · have h2 : other (zEdge2 z) z.1 = v.1 := by
            rcases hinc with p | p
            · exact (h1 (congrArg Subtype.val p)).elim
            · exact congrArg Subtype.val p
          simp only [h1, ↓reduceIte]
          have hinc2 : FM.inc (zEdge2 z) z.1 := ((hzSpec z).2.1 _).mpr (Or.inr rfl)
          have hinc_v : FM.inc (zEdge2 z) v.1 := h2 ▸ hother_inc (zEdge2 z) z.1 hinc2
          have ho_eq : other (zEdge2 z) v.1 = z.1 := by
            have hzv : z.1 ≠ v.1 := fun h => by have := v.2; rw [← h, z.2] at this; omega
            dsimp only [other] at h2 ⊢
            rcases hinc2 with p | p
            · simp only [p, ↓reduceIte, hzv]
            · have hne : FM.end₁ (zEdge2 z) ≠ z.1 := fun h => FM.ne (zEdge2 z) (h.trans p.symm)
              simp only [hne, ↓reduceIte] at h2
              simp only [h2, ↓reduceIte, p]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc_v, by rw [ho_eq, z.2]⟩
    · -- Injectivity!
      intro e₁ he₁ e₂ he₂ heq
      have hinc_z : ∀ (z : {z : Finset α ⊕ α // FM.deg z = 2}),
          FM.inc (if other (zEdge1 z) z.1 = v.1 then zEdge1 z else zEdge2 z) z.1 := by
        intro z; split_ifs
        · exact ((hzSpec z).2.1 _).mpr (Or.inl rfl)
        · exact ((hzSpec z).2.1 _).mpr (Or.inr rfl)
      have hinc_v_z : ∀ (z : {z : Finset α ⊕ α // FM.deg z = 2}),
          Sum.inr z ∈ Finset.univ.filter (fun e : E₂ => M₂.end₁ e = v ∨ M₂.end₂ e = v) →
          FM.inc (if other (zEdge1 z) z.1 = v.1 then zEdge1 z else zEdge2 z) v.1 := by
        intro z hz
        have h := (Finset.mem_filter.mp hz).2
        dsimp only [M₂] at h
        split_ifs with h1
        · exact h1 ▸ hother_inc _ _ (((hzSpec z).2.1 _).mpr (Or.inl rfl))
        · have h2 : other (zEdge2 z) z.1 = v.1 := by
            rcases h with p | p
            · exact (h1 (congrArg Subtype.val p)).elim
            · exact congrArg Subtype.val p
          exact h2 ▸ hother_inc _ _ (((hzSpec z).2.1 _).mpr (Or.inr rfl))
      cases e₁ with
      | inl u₁ =>
        cases e₂ with
        | inl u₂ =>
          dsimp only at heq
          exact congrArg Sum.inl (Subtype.ext heq)
        | inr z₂ =>
          exfalso
          dsimp only at heq
          have h1 : FM.inc u₁.1 z₂.1 := heq ▸ hinc_z z₂
          rcases h1 with p | p
          · have := u₁.2.1; rw [p, z₂.2] at this; omega
          · have := u₁.2.2; rw [p, z₂.2] at this; omega
      | inr z₁ =>
        cases e₂ with
        | inl u₂ =>
          exfalso
          dsimp only at heq
          have h1 : FM.inc u₂.1 z₁.1 := heq.symm ▸ hinc_z z₁
          rcases h1 with p | p
          · have := u₂.2.1; rw [p, z₁.2] at this; omega
          · have := u₂.2.2; rw [p, z₁.2] at this; omega
        | inr z₂ =>
          dsimp only at heq
          apply congrArg Sum.inr; apply Subtype.ext
          set u := if other (zEdge1 z₁) z₁.1 = v.1 then zEdge1 z₁ else zEdge2 z₁
          have h1 : FM.inc u z₁.1 := hinc_z z₁
          have h2 : FM.inc u z₂.1 := heq ▸ hinc_z z₂
          have hv : FM.inc u v.1 := hinc_v_z z₁ he₁
          have hzv1 : z₁.1 ≠ v.1 := fun h => by have := v.2; rw [← h, z₁.2] at this; omega
          have hzv2 : z₂.1 ≠ v.1 := fun h => by have := v.2; rw [← h, z₂.2] at this; omega
          rcases h1 with p1 | p1 <;> rcases h2 with p2 | p2 <;> rcases hv with pv | pv
          · exact p1.symm.trans p2
          · exact p1.symm.trans p2
          · exact (hzv1 (p1.symm.trans pv)).elim
          · exact (hzv2 (p2.symm.trans pv)).elim
          · exact (hzv2 (p2.symm.trans pv)).elim
          · exact (hzv1 (p1.symm.trans pv)).elim
          · exact p1.symm.trans p2
          · exact p1.symm.trans p2
    · -- Surjectivity!
      intro u hu
      obtain ⟨huw, hge2⟩ := (Finset.mem_filter.mp hu).2
      by_cases h3 : 3 ≤ FM.deg (other u v.1)
      · have hu_both : 3 ≤ FM.deg (FM.end₁ u) ∧ 3 ≤ FM.deg (FM.end₂ u) := by
          dsimp only [other] at h3
          rcases huw with h1 | h2
          · simp only [h1, ↓reduceIte] at h3; exact ⟨h1.symm ▸ v.2, h3⟩
          · have hne : FM.end₁ u ≠ v.1 := fun h => FM.ne u (h.trans h2.symm)
            simp only [hne, ↓reduceIte] at h3; exact ⟨h3, h2.symm ▸ v.2⟩
        refine ⟨Sum.inl ⟨u, hu_both⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rcases huw with h1 | h2
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Subtype.ext h2)
      · have hz2 : FM.deg (other u v.1) = 2 := by omega
        let z : {z : Finset α ⊕ α // FM.deg z = 2} := ⟨other u v.1, hz2⟩
        have huz : FM.inc u z.1 := hother_inc u v.1 huw
        have ho_uz : other u z.1 = v.1 := by
          dsimp only [z, other]
          rcases huw with h1 | h2
          · have hne : v.1 ≠ FM.end₂ u := fun h => FM.ne u (h1.trans h)
            simp only [h1, ↓reduceIte, hne]
          · have hne : FM.end₁ u ≠ v.1 := fun h => FM.ne u (h.trans h2.symm)
            simp only [hne, ↓reduceIte]; exact h2
        rcases ((hzSpec z).2.1 u).mp huz with hu1 | hu2
        · have hv1 : other (zEdge1 z) z.1 = v.1 := hu1 ▸ ho_uz
          refine ⟨Sum.inr z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Subtype.ext hv1)⟩, ?_⟩
          simp [hv1, hu1]
        · have hv2 : other (zEdge2 z) z.1 = v.1 := hu2 ▸ ho_uz
          have hne1 : other (zEdge1 z) z.1 ≠ v.1 := fun h => (hzSpec z).2.2.1 (h.trans hv2.symm)
          refine ⟨Sum.inr z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Subtype.ext hv2)⟩, ?_⟩
          simp [hne1, hu2]
  -- Check `2 ≤ Fintype.card V₂`!
  have hcard_V2 : 2 ≤ Fintype.card V₂ := by
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u₀⟩ := (inferInstance : Nonempty α)
    have hsum0 := hFM_sum u₀
    have hex1 : ∃ v₁ : V₂, True := by
      by_cases h1 : 3 ≤ FM.deg (FM.end₁ u₀)
      · exact ⟨⟨FM.end₁ u₀, h1⟩, trivial⟩
      · exact ⟨⟨FM.end₂ u₀, by omega⟩, trivial⟩
    obtain ⟨v₁, _⟩ := hex1
    obtain ⟨u₁, hu1⟩ := hnotStar v₁.1
    have hsum1 := hFM_sum u₁
    have hex2 : ∃ v₂ : V₂, v₂ ≠ v₁ := by
      by_cases h1 : 3 ≤ FM.deg (FM.end₁ u₁)
      · exact ⟨⟨FM.end₁ u₁, h1⟩, fun h => hu1 (Or.inl (congrArg Subtype.val h))⟩
      · exact ⟨⟨FM.end₂ u₁, by omega⟩, fun h => hu1 (Or.inr (congrArg Subtype.val h))⟩
    obtain ⟨v₂, hv12⟩ := hex2
    have hsub : ({v₁, v₂} : Finset V₂) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hv12.symm, Finset.card_univ] at this
    exact this
  -- Check `edge_deg_sum`: `k + 2 ≤ M₂.deg (M₂.end₁ e) + M₂.deg (M₂.end₂ e)`!
  have hedge_sum : ∀ e : E₂, k + 2 ≤ M₂.deg (M₂.end₁ e) + M₂.deg (M₂.end₂ e) := by
    intro e
    rw [hdeg_M2, hdeg_M2]
    cases e with
    | inl u =>
      dsimp only [M₂]
      by_cases hl1 : ∃ e' : α, FM.inc e' (FM.end₁ u.1) ∧ FM.deg (other e' (FM.end₁ u.1)) = 1
      · have h1 := hpendant _ hl1
        have h2 := hdegF1_ge _ u.2.2
        omega
      · by_cases hl2 : ∃ e' : α, FM.inc e' (FM.end₂ u.1) ∧ FM.deg (other e' (FM.end₂ u.1)) = 1
        · have h1 := hdegF1_ge _ u.2.1
          have h2 := hpendant _ hl2
          omega
        · push Not at hl1 hl2
          have heq1 : degF1 (FM.end₁ u.1) = FM.deg (FM.end₁ u.1) := by
            unfold degF1 MGraph.deg MGraph.degIn
            congr 1; ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.1, fun h => ⟨h, by
              change 2 ≤ FM.deg (other e' (FM.end₁ u.1))
              have hpos : 1 ≤ FM.deg (other e' (FM.end₁ u.1)) :=
                Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother_inc _ _ h⟩⟩
              have hne1 := hl1 e' h; omega⟩⟩
          have heq2 : degF1 (FM.end₂ u.1) = FM.deg (FM.end₂ u.1) := by
            unfold degF1 MGraph.deg MGraph.degIn
            congr 1; ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.1, fun h => ⟨h, by
              change 2 ≤ FM.deg (other e' (FM.end₂ u.1))
              have hpos : 1 ≤ FM.deg (other e' (FM.end₂ u.1)) :=
                Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother_inc _ _ h⟩⟩
              have hne1 := hl2 e' h; omega⟩⟩
          rw [heq1, heq2]; exact hFM_sum u.1
    | inr z =>
      dsimp only [M₂]
      have hge_k : ∀ w : Finset α ⊕ α, k ≤ FM.deg w → k ≤ degF1 w := by
        intro w hwk
        by_cases hl : ∃ e' : α, FM.inc e' w ∧ FM.deg (other e' w) = 1
        · exact hpendant w hl
        · push Not at hl
          have heq : degF1 w = FM.deg w := by
            unfold degF1 MGraph.deg MGraph.degIn
            congr 1; ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.1, fun h => ⟨h, by
              change 2 ≤ FM.deg (other e' w)
              have hpos : 1 ≤ FM.deg (other e' w) :=
                Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother_inc _ _ h⟩⟩
              have hne1 := hl e' h; omega⟩⟩
          omega
      have h1 := hge_k _ (hzSpec z).2.2.2.1
      have h2 := hge_k _ (hzSpec z).2.2.2.2
      omega
  -- Check `cut_ge` via `A⁺` lifting!
  have hcut_ge : ∀ A : Finset V₂,
      (A.Nonempty → A ≠ Finset.univ → 3 ≤ M₂.cutSize A) ∧
      (2 ≤ A.card → (∃ e : E₂, M₂.end₁ e ∉ A ∧ M₂.end₂ e ∉ A) → min k 6 ≤ M₂.cutSize A) := by
    intro A
    -- Helper: if `S ⊆ V₂` is independent in `M₂`, then `∑ v ∈ S, M₂.deg v ≤ M₂.cutSize S`.
    have hind_cut : ∀ (S : Finset V₂), (∀ e : E₂, ¬(M₂.end₁ e ∈ S ∧ M₂.end₂ e ∈ S)) →
        3 * S.card ≤ M₂.cutSize S := by
      intro S hind
      have hbi : (Finset.univ.filter fun e : E₂ =>
          (M₂.end₁ e ∈ S ∧ M₂.end₂ e ∉ S) ∨ (M₂.end₁ e ∉ S ∧ M₂.end₂ e ∈ S)) =
          S.biUnion (fun v => Finset.univ.filter fun e : E₂ => M₂.end₁ e = v ∨ M₂.end₂ e = v) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact ⟨M₂.end₁ e, h1, Or.inl rfl⟩
          · exact ⟨M₂.end₂ e, h2, Or.inr rfl⟩
        · rintro ⟨v, hvS, hinc⟩
          rcases hinc with rfl | rfl
          · exact Or.inl ⟨hvS, fun h2 => hind e ⟨hvS, h2⟩⟩
          · exact Or.inr ⟨fun h1 => hind e ⟨h1, hvS⟩, hvS⟩
      have hdisj_bi : (S : Set V₂).PairwiseDisjoint
          (fun v => Finset.univ.filter fun e : E₂ => M₂.end₁ e = v ∨ M₂.end₂ e = v) := by
        intro v₁ hv₁ v₂ hv₂ hne
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        have hi1 := (Finset.mem_filter.mp h1).2
        have hi2 := (Finset.mem_filter.mp h2).2
        rcases hi1 with p1 | p1 <;> rcases hi2 with p2 | p2
        · exact hne (p1.symm.trans p2)
        · exact hind e ⟨p1 ▸ hv₁, p2 ▸ hv₂⟩
        · exact hind e ⟨p2 ▸ hv₂, p1 ▸ hv₁⟩
        · exact hne (p1.symm.trans p2)
      unfold MGraph.cutSize
      rw [hbi, Finset.card_biUnion hdisj_bi]
      calc 3 * S.card = ∑ _ ∈ S, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ v ∈ S, M₂.deg v := Finset.sum_le_sum fun v _ => by rw [hdeg_M2 v]; exact hdegF1_ge v.1 v.2
    -- Lift `A` to `A⁺ ⊆ Finset α ⊕ α`!
    let Aplus : Finset (Finset α ⊕ α) := Finset.univ.filter fun w =>
      (∃ h : 3 ≤ FM.deg w, (⟨w, h⟩ : V₂) ∈ A) ∨
      (FM.deg w = 1 ∧ ∃ u : α, FM.inc u w ∧ ∃ h : 3 ≤ FM.deg (other u w), (⟨other u w, h⟩ : V₂) ∈ A) ∨
      (FM.deg w = 2 ∧ ∀ u : α, FM.inc u w → ∃ h : 3 ≤ FM.deg (other u w), (⟨other u w, h⟩ : V₂) ∈ A)
    have hmem_Aplus_V2 : ∀ v : V₂, v.1 ∈ Aplus ↔ v ∈ A := by
      intro v
      simp only [Aplus, Finset.mem_filter, Finset.mem_univ, true_and]
      have hv3 := v.2
      constructor
      · rintro (⟨_, h⟩ | ⟨h1, _⟩ | ⟨h2, _⟩)
        · exact h
        · omega
        · omega
      · intro h; exact Or.inl ⟨hv3, h⟩
    -- Helper: no edge crossing `Aplus` can have a degree-1 endpoint!
    have hcut_no_leaf : ∀ e : α,
        ((FM.end₁ e ∈ Aplus ∧ FM.end₂ e ∉ Aplus) ∨ (FM.end₁ e ∉ Aplus ∧ FM.end₂ e ∈ Aplus)) →
        2 ≤ FM.deg (FM.end₁ e) ∧ 2 ≤ FM.deg (FM.end₂ e) := by
      intro e hcr
      have hpos1 : 1 ≤ FM.deg (FM.end₁ e) := Finset.card_pos.mpr ⟨e, by simp⟩
      have hpos2 : 1 ≤ FM.deg (FM.end₂ e) := Finset.card_pos.mpr ⟨e, by simp⟩
      have hne1 : FM.deg (FM.end₁ e) ≠ 1 := by
        intro hdeg1
        have h2 : 3 ≤ FM.deg (FM.end₂ e) := by have := hFM_sum e; omega
        have hmem1 : FM.end₁ e ∈ Aplus ↔ (⟨FM.end₂ e, h2⟩ : V₂) ∈ A := by
          simp only [Aplus, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h3, _⟩ | ⟨_, u', hu'1, _, hu'A⟩ | ⟨h2', _⟩)
            · omega
            · have hu'eq : u' = e := by
                obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hdeg1
                have m1 : u' ∈ Finset.univ.filter (fun e' : α => FM.end₁ e' = FM.end₁ e ∨ FM.end₂ e' = FM.end₁ e) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'1⟩
                have m2 : e ∈ Finset.univ.filter (fun e' : α => FM.end₁ e' = FM.end₁ e ∨ FM.end₂ e' = FM.end₁ e) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
                rw [he0, Finset.mem_singleton] at m1 m2
                exact m1.trans m2.symm
              subst hu'eq
              have ho : other u' (FM.end₁ u') = FM.end₂ u' := by simp [other]
              simpa [ho] using hu'A
            · omega
          · intro hA2
            refine Or.inr (Or.inl ⟨hdeg1, e, Or.inl rfl, ?_⟩)
            have ho : other e (FM.end₁ e) = FM.end₂ e := by simp [other]
            exact ⟨ho.symm ▸ h2, by simpa [ho] using hA2⟩
        have hmem2 : FM.end₂ e ∈ Aplus ↔ (⟨FM.end₂ e, h2⟩ : V₂) ∈ A := hmem_Aplus_V2 ⟨FM.end₂ e, h2⟩
        rcases hcr with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact b (hmem2.mpr (hmem1.mp a)); exact a (hmem1.mpr (hmem2.mp b))]
      have hne2 : FM.deg (FM.end₂ e) ≠ 1 := by
        intro hdeg1
        have h1 : 3 ≤ FM.deg (FM.end₁ e) := by have := hFM_sum e; omega
        have hmem2 : FM.end₂ e ∈ Aplus ↔ (⟨FM.end₁ e, h1⟩ : V₂) ∈ A := by
          simp only [Aplus, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h3, _⟩ | ⟨_, u', hu'2, _, hu'A⟩ | ⟨h2', _⟩)
            · omega
            · have hu'eq : u' = e := by
                obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hdeg1
                have m1 : u' ∈ Finset.univ.filter (fun e' : α => FM.end₁ e' = FM.end₂ e ∨ FM.end₂ e' = FM.end₂ e) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'2⟩
                have m2 : e ∈ Finset.univ.filter (fun e' : α => FM.end₁ e' = FM.end₂ e ∨ FM.end₂ e' = FM.end₂ e) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
                rw [he0, Finset.mem_singleton] at m1 m2
                exact m1.trans m2.symm
              subst hu'eq
              have ho : other u' (FM.end₂ u') = FM.end₁ u' := by simp [other, FM.ne u']
              simpa [ho] using hu'A
            · omega
          · intro hA1
            refine Or.inr (Or.inl ⟨hdeg1, e, Or.inr rfl, ?_⟩)
            have ho : other e (FM.end₂ e) = FM.end₁ e := by simp [other, FM.ne e]
            exact ⟨ho.symm ▸ h1, by simpa [ho] using hA1⟩
        have hmem1 : FM.end₁ e ∈ Aplus ↔ (⟨FM.end₁ e, h1⟩ : V₂) ∈ A := hmem_Aplus_V2 ⟨FM.end₁ e, h1⟩
        rcases hcr with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact b (hmem2.mpr (hmem1.mp a)); exact a (hmem1.mpr (hmem2.mp b))]
      exact ⟨by omega, by omega⟩
    -- Prove `FM.cutSize Aplus = M₂.cutSize A`!
    have hcut_eq : FM.cutSize Aplus = M₂.cutSize A := by
      unfold MGraph.cutSize
      let f_bij : ∀ e : α, e ∈ Finset.univ.filter (fun e : α =>
          (FM.end₁ e ∈ Aplus ∧ FM.end₂ e ∉ Aplus) ∨ (FM.end₁ e ∉ Aplus ∧ FM.end₂ e ∈ Aplus)) → E₂ :=
        fun e he =>
          if h1 : 3 ≤ FM.deg (FM.end₁ e) then
            if h2 : 3 ≤ FM.deg (FM.end₂ e) then Sum.inl ⟨e, h1, h2⟩
            else Sum.inr ⟨FM.end₂ e, by have := (hcut_no_leaf e (Finset.mem_filter.mp he).2).2; omega⟩
          else Sum.inr ⟨FM.end₁ e, by have := (hcut_no_leaf e (Finset.mem_filter.mp he).2).1; omega⟩
      refine Finset.card_bij f_bij ?_ ?_ ?_
      · -- Maps into crossing edges of `M₂`!
        intro e he
        have hcr := (Finset.mem_filter.mp he).2
        simp only [f_bij, Finset.mem_filter, Finset.mem_univ, true_and]
        have hz_cross : ∀ (z : {z : Finset α ⊕ α // FM.deg z = 2}) (w : V₂),
            FM.inc e z.1 → FM.inc e w.1 →
            ((w.1 ∈ Aplus ∧ z.1 ∉ Aplus) ∨ (w.1 ∉ Aplus ∧ z.1 ∈ Aplus)) →
            (M₂.end₁ (Sum.inr z) ∈ A ∧ M₂.end₂ (Sum.inr z) ∉ A) ∨
            (M₂.end₁ (Sum.inr z) ∉ A ∧ M₂.end₂ (Sum.inr z) ∈ A) := by
          intro z w hez hew hcrz
          have hz_iff : z.1 ∈ Aplus ↔ M₂.end₁ (Sum.inr z) ∈ A ∧ M₂.end₂ (Sum.inr z) ∈ A := by
            simp only [Aplus, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨h3, _⟩ | ⟨h1, _⟩ | ⟨_, hall⟩)
              · have := z.2; omega
              · have := z.2; omega
              · obtain ⟨_, h1⟩ := hall (zEdge1 z) (((hzSpec z).2.1 _).mpr (Or.inl rfl))
                obtain ⟨_, h2⟩ := hall (zEdge2 z) (((hzSpec z).2.1 _).mpr (Or.inr rfl))
                exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              refine Or.inr (Or.inr ⟨z.2, fun u huz => ?_⟩)
              rcases ((hzSpec z).2.1 u).mp huz with rfl | rfl
              · exact ⟨by have := (hzSpec z).2.2.2.1; omega, h1⟩
              · exact ⟨by have := (hzSpec z).2.2.2.2; omega, h2⟩
          have hw_eq : w = M₂.end₁ (Sum.inr z) ∨ w = M₂.end₂ (Sum.inr z) := by
            have ho : other e z.1 = w.1 := by
              dsimp only [other]
              rcases hez with p | p
              · simp only [p, ↓reduceIte]
                rcases hew with q | q
                · exact (FM.ne e (p.trans (by have := w.2; rw [← q, p, z.2] at this; omega))).elim
                · exact q
              · have hne : FM.end₁ e ≠ z.1 := fun h => FM.ne e (h.trans p.symm)
                simp only [hne, ↓reduceIte]
                rcases hew with q | q
                · exact q
                · exact (FM.ne e (by have := w.2; rw [← q, p, z.2] at this; omega)).elim
            rcases ((hzSpec z).2.1 e).mp hez with rfl | rfl
            · exact Or.inl (Subtype.ext ho.symm)
            · exact Or.inr (Subtype.ext ho.symm)
          rw [hmem_Aplus_V2 w, hz_iff] at hcrz
          rcases hw_eq with rfl | rfl
          · rcases hcrz with ⟨h1, hn⟩ | ⟨hn, h1, _⟩
            · exact Or.inl ⟨h1, fun h2 => hn ⟨h1, h2⟩⟩
            · exact (hn h1).elim
          · rcases hcrz with ⟨h2, hn⟩ | ⟨hn, _, h2⟩
            · exact Or.inr ⟨fun h1 => hn ⟨h1, h2⟩, h2⟩
            · exact (hn h2).elim
        split_ifs with h1 h2
        · dsimp only [M₂]
          rwa [hmem_Aplus_V2 ⟨FM.end₁ e, h1⟩, hmem_Aplus_V2 ⟨FM.end₂ e, h2⟩] at hcr
        · exact hz_cross ⟨FM.end₂ e, _⟩ ⟨FM.end₁ e, h1⟩ (Or.inr rfl) (Or.inl rfl) hcr
        · have h2' : 3 ≤ FM.deg (FM.end₂ e) := by have := hFM_sum e; omega
          exact hz_cross ⟨FM.end₁ e, _⟩ ⟨FM.end₂ e, h2'⟩ (Or.inl rfl) (Or.inr rfl)
            (hcr.symm.imp And.symm And.symm)
      · -- Injectivity!
        intro e₁ he₁ e₂ he₂ heq
        have hcr1 := (Finset.mem_filter.mp he₁).2
        have hcr2 := (Finset.mem_filter.mp he₂).2
        have hdeg2_uniq : ∀ (z : {z : Finset α ⊕ α // FM.deg z = 2}) (u₁ u₂ : α),
            FM.inc u₁ z.1 → FM.inc u₂ z.1 →
            ((FM.end₁ u₁ ∈ Aplus ∧ FM.end₂ u₁ ∉ Aplus) ∨ (FM.end₁ u₁ ∉ Aplus ∧ FM.end₂ u₁ ∈ Aplus)) →
            ((FM.end₁ u₂ ∈ Aplus ∧ FM.end₂ u₂ ∉ Aplus) ∨ (FM.end₁ u₂ ∉ Aplus ∧ FM.end₂ u₂ ∈ Aplus)) →
            u₁ = u₂ := by
          intro z u₁ u₂ hu1z hu2z hcu1 hcu2
          have hz_not : z.1 ∉ Aplus := by
            intro hzA
            have h1 := (Finset.mem_filter.mp hzA).2
            rcases h1 with ⟨h3, _⟩ | ⟨h1', _⟩ | ⟨_, hall⟩
            · have := z.2; omega
            · have := z.2; omega
            · obtain ⟨ho3, hoA⟩ := hall u₁ hu1z
              have ho_in : other u₁ z.1 ∈ Aplus := (hmem_Aplus_V2 ⟨other u₁ z.1, ho3⟩).mpr hoA
              dsimp only [other] at ho_in
              rcases hu1z with p | p
              · simp only [p, ↓reduceIte] at ho_in
                rcases hcu1 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h ho_in; exact h (p.symm ▸ hzA)]
              · have hne : FM.end₁ u₁ ≠ z.1 := fun h => FM.ne u₁ (h.trans p.symm)
                simp only [hne, ↓reduceIte] at ho_in
                rcases hcu1 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h (p.symm ▸ hzA); exact h ho_in]
          have ho_inA : ∀ u : α, FM.inc u z.1 →
              ((FM.end₁ u ∈ Aplus ∧ FM.end₂ u ∉ Aplus) ∨ (FM.end₁ u ∉ Aplus ∧ FM.end₂ u ∈ Aplus)) →
              ∃ h : 3 ≤ FM.deg (other u z.1), (⟨other u z.1, h⟩ : V₂) ∈ A := by
            intro u huz hcu
            have ho3 : 3 ≤ FM.deg (other u z.1) := by have := hother_sum u z.1 huz; rw [z.2] at this; omega
            refine ⟨ho3, (hmem_Aplus_V2 ⟨other u z.1, ho3⟩).mp ?_⟩
            dsimp only [other]
            rcases huz with p | p
            · simp only [p, ↓reduceIte]
              rcases hcu with ⟨h, _⟩ | ⟨_, h⟩
              · exact (hz_not (p ▸ h)).elim
              · exact h
            · have hne : FM.end₁ u ≠ z.1 := fun h => FM.ne u (h.trans p.symm)
              simp only [hne, ↓reduceIte]
              rcases hcu with ⟨h, _⟩ | ⟨_, h⟩
              · exact h
              · exact (hz_not (p ▸ h)).elim
          by_contra hne12
          apply hz_not
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨z.2, fun u huz => ?_⟩)⟩
          have hpair : u = u₁ ∨ u = u₂ := by
            rcases ((hzSpec z).2.1 u).mp huz with rfl | rfl <;>
              rcases ((hzSpec z).2.1 u₁).mp hu1z with h1 | h1 <;>
              rcases ((hzSpec z).2.1 u₂).mp hu2z with h2 | h2
            all_goals first | exact Or.inl h1.symm | exact Or.inr h2.symm | exact (hne12 (h1.trans h2.symm)).elim
          rcases hpair with rfl | rfl
          · exact ho_inA u hu1z hcu1
          · exact ho_inA u hu2z hcu2
        dsimp only [f_bij] at heq
        by_cases a1 : 3 ≤ FM.deg (FM.end₁ e₁)
        · by_cases a2 : 3 ≤ FM.deg (FM.end₂ e₁)
          · by_cases b1 : 3 ≤ FM.deg (FM.end₁ e₂)
            · by_cases b2 : 3 ≤ FM.deg (FM.end₂ e₂)
              · simp only [a1, a2, b1, b2, ↓reduceDIte] at heq
                exact congrArg Subtype.val (Sum.inl.inj heq)
              · simp only [a1, a2, b1, b2, ↓reduceDIte] at heq; cases heq
            · simp only [a1, a2, b1, ↓reduceDIte] at heq; cases heq
          · by_cases b1 : 3 ≤ FM.deg (FM.end₁ e₂)
            · by_cases b2 : 3 ≤ FM.deg (FM.end₂ e₂)
              · simp only [a1, a2, b1, b2, ↓reduceDIte] at heq; cases heq
              · simp only [a1, a2, b1, b2, ↓reduceDIte] at heq
                exact hdeg2_uniq ⟨FM.end₂ e₁, _⟩ e₁ e₂ (Or.inr rfl)
                  (Or.inr (congrArg Subtype.val (Sum.inr.inj heq)).symm) hcr1 hcr2
            · simp only [a1, a2, b1, ↓reduceDIte] at heq
              exact hdeg2_uniq ⟨FM.end₂ e₁, _⟩ e₁ e₂ (Or.inr rfl)
                (Or.inl (congrArg Subtype.val (Sum.inr.inj heq)).symm) hcr1 hcr2
        · by_cases b1 : 3 ≤ FM.deg (FM.end₁ e₂)
          · by_cases b2 : 3 ≤ FM.deg (FM.end₂ e₂)
            · simp only [a1, b1, b2, ↓reduceDIte] at heq; cases heq
            · simp only [a1, b1, b2, ↓reduceDIte] at heq
              exact hdeg2_uniq ⟨FM.end₁ e₁, _⟩ e₁ e₂ (Or.inl rfl)
                (Or.inr (congrArg Subtype.val (Sum.inr.inj heq)).symm) hcr1 hcr2
          · simp only [a1, b1, ↓reduceDIte] at heq
            exact hdeg2_uniq ⟨FM.end₁ e₁, _⟩ e₁ e₂ (Or.inl rfl)
              (Or.inl (congrArg Subtype.val (Sum.inr.inj heq)).symm) hcr1 hcr2
      · -- Surjectivity!
        intro e he
        have hcr := (Finset.mem_filter.mp he).2
        cases e with
        | inl u =>
          refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [f_bij, u.2.1, u.2.2]⟩
          rwa [hmem_Aplus_V2 ⟨FM.end₁ u.1, u.2.1⟩, hmem_Aplus_V2 ⟨FM.end₂ u.1, u.2.2⟩]
        | inr z =>
          dsimp only [M₂] at hcr
          have hz_not : z.1 ∉ Aplus := by
            intro hzA
            rcases (Finset.mem_filter.mp hzA).2 with ⟨h3, _⟩ | ⟨h1, _⟩ | ⟨_, hall⟩
            · have := z.2; omega
            · have := z.2; omega
            · obtain ⟨_, h1⟩ := hall (zEdge1 z) (((hzSpec z).2.1 _).mpr (Or.inl rfl))
              obtain ⟨_, h2⟩ := hall (zEdge2 z) (((hzSpec z).2.1 _).mpr (Or.inr rfl))
              rcases hcr with ⟨_, hn⟩ | ⟨hn, _⟩ <;> [exact hn h2; exact hn h1]
          have hpick : ∀ (u : α) (hu : FM.inc u z.1) (ho3 : 3 ≤ FM.deg (other u z.1)),
              (⟨other u z.1, ho3⟩ : V₂) ∈ A →
              ∃ (e' : α) (he' : e' ∈ Finset.univ.filter (fun e : α =>
                (FM.end₁ e ∈ Aplus ∧ FM.end₂ e ∉ Aplus) ∨ (FM.end₁ e ∉ Aplus ∧ FM.end₂ e ∈ Aplus))),
              f_bij e' he' = Sum.inr z := by
            intro u huz ho3 hoA
            have hoAplus : other u z.1 ∈ Aplus := (hmem_Aplus_V2 ⟨other u z.1, ho3⟩).mpr hoA
            refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only [other] at hoAplus
              rcases huz with p | p
              · simp only [p, ↓reduceIte] at hoAplus
                exact Or.inr ⟨p.symm ▸ hz_not, hoAplus⟩
              · have hne : FM.end₁ u ≠ z.1 := fun h => FM.ne u (h.trans p.symm)
                simp only [hne, ↓reduceIte] at hoAplus
                exact Or.inl ⟨hoAplus, p.symm ▸ hz_not⟩
            · dsimp only [f_bij]
              rcases huz with p | p
              · have h1not : ¬(3 ≤ FM.deg (FM.end₁ u)) := by rw [p, z.2]; omega
                simp only [h1not, ↓reduceDIte]
                exact congrArg Sum.inr (Subtype.ext p)
              · have h2not : ¬(3 ≤ FM.deg (FM.end₂ u)) := by rw [p, z.2]; omega
                have h1ge : 3 ≤ FM.deg (FM.end₁ u) := by have := hFM_sum u; rw [p, z.2] at this; omega
                simp only [h1ge, h2not, ↓reduceDIte]
                exact congrArg Sum.inr (Subtype.ext p)
          rcases hcr with ⟨h1A, _⟩ | ⟨_, h2A⟩
          · exact hpick (zEdge1 z) (((hzSpec z).2.1 _).mpr (Or.inl rfl))
              (by have := (hzSpec z).2.2.2.1; omega) h1A
          · exact hpick (zEdge2 z) (((hzSpec z).2.1 _).mpr (Or.inr rfl))
              (by have := (hzSpec z).2.2.2.2; omega) h2A
    -- Deduce BOTH parts of `hcut_ge` from `hcut_eq` and Essential `k`-Edge-Connectivity!
    have hA_ind_of_no : (¬∃ u : α, FM.end₁ u ∈ Aplus ∧ FM.end₂ u ∈ Aplus) →
        ∀ e : E₂, ¬(M₂.end₁ e ∈ A ∧ M₂.end₂ e ∈ A) := by
      intro hno e ⟨h1, h2⟩
      cases e with
      | inl u =>
        exact hno ⟨u.1, (hmem_Aplus_V2 ⟨FM.end₁ u.1, u.2.1⟩).mpr h1,
          (hmem_Aplus_V2 ⟨FM.end₂ u.1, u.2.2⟩).mpr h2⟩
      | inr z =>
        have hzA : z.1 ∈ Aplus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨z.2, fun u huz => by
          rcases ((hzSpec z).2.1 u).mp huz with rfl | rfl
          · exact ⟨by have := (hzSpec z).2.2.2.1; omega, h1⟩
          · exact ⟨by have := (hzSpec z).2.2.2.2; omega, h2⟩⟩)⟩
        have he1_z : FM.inc (zEdge1 z) z.1 := ((hzSpec z).2.1 _).mpr (Or.inl rfl)
        have ho1A : other (zEdge1 z) z.1 ∈ Aplus := (hmem_Aplus_V2 _).mpr h1
        dsimp only [other] at ho1A
        rcases he1_z with p | p
        · simp only [p, ↓reduceIte] at ho1A; exact hno ⟨zEdge1 z, p.symm ▸ hzA, ho1A⟩
        · have hne : FM.end₁ (zEdge1 z) ≠ z.1 := fun h => FM.ne (zEdge1 z) (h.trans p.symm)
          simp only [hne, ↓reduceIte] at ho1A; exact hno ⟨zEdge1 z, ho1A, p.symm ▸ hzA⟩
    have hB_ind_of_no : (¬∃ u : α, FM.end₁ u ∉ Aplus ∧ FM.end₂ u ∉ Aplus) →
        ∀ e : E₂, ¬(M₂.end₁ e ∉ A ∧ M₂.end₂ e ∉ A) := by
      intro hno e ⟨h1, h2⟩
      cases e with
      | inl u =>
        exact hno ⟨u.1, fun h => h1 ((hmem_Aplus_V2 ⟨FM.end₁ u.1, u.2.1⟩).mp h),
          fun h => h2 ((hmem_Aplus_V2 ⟨FM.end₂ u.1, u.2.2⟩).mp h)⟩
      | inr z =>
        have hz_not : z.1 ∉ Aplus := by
          intro hzA
          rcases (Finset.mem_filter.mp hzA).2 with ⟨h3, _⟩ | ⟨h1', _⟩ | ⟨_, hall⟩
          · have := z.2; omega
          · have := z.2; omega
          · exact h1 (hall (zEdge1 z) (((hzSpec z).2.1 _).mpr (Or.inl rfl))).2
        have he1_z : FM.inc (zEdge1 z) z.1 := ((hzSpec z).2.1 _).mpr (Or.inl rfl)
        have ho1_not : other (zEdge1 z) z.1 ∉ Aplus := fun h => h1 ((hmem_Aplus_V2 _).mp h)
        dsimp only [other] at ho1_not
        rcases he1_z with p | p
        · simp only [p, ↓reduceIte] at ho1_not; exact hno ⟨zEdge1 z, p.symm ▸ hz_not, ho1_not⟩
        · have hne : FM.end₁ (zEdge1 z) ≠ z.1 := fun h => FM.ne (zEdge1 z) (h.trans p.symm)
          simp only [hne, ↓reduceIte] at ho1_not; exact hno ⟨zEdge1 z, ho1_not, p.symm ▸ hz_not⟩
    have hcut_compl : M₂.cutSize (Finset.univ \ A) = M₂.cutSize A := by
      unfold MGraph.cutSize; congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_not]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
    constructor
    · intro hAne hAuniv
      by_cases hA_e : ∃ u : α, FM.end₁ u ∈ Aplus ∧ FM.end₂ u ∈ Aplus
      · by_cases hB_e : ∃ u : α, FM.end₁ u ∉ Aplus ∧ FM.end₂ u ∉ Aplus
        · have hkc : vertexConnectivity H ≤ FM.cutSize Aplus :=
            cf_rootMGraph_essential_edgeConn hclaw hclosed Aplus hA_e hB_e
          omega
        · have hcompl_ne : (Finset.univ \ A).Nonempty :=
            Finset.sdiff_nonempty.mpr fun h => hAuniv (Finset.Subset.antisymm (Finset.subset_univ A) h)
          have h3 := hind_cut (Finset.univ \ A) (fun e ⟨p1, p2⟩ =>
            hB_ind_of_no hB_e e ⟨(Finset.mem_sdiff.mp p1).2, (Finset.mem_sdiff.mp p2).2⟩)
          have hpos := Finset.card_pos.mpr hcompl_ne
          rw [hcut_compl] at h3; omega
      · have h3 := hind_cut A (hA_ind_of_no hA_e)
        have hpos := Finset.card_pos.mpr hAne
        omega
    · intro hA2 hB_edge2
      have hB_e : ∃ u : α, FM.end₁ u ∉ Aplus ∧ FM.end₂ u ∉ Aplus := by
        by_contra hno
        obtain ⟨e, h1, h2⟩ := hB_edge2
        exact hB_ind_of_no hno e ⟨h1, h2⟩
      by_cases hA_e : ∃ u : α, FM.end₁ u ∈ Aplus ∧ FM.end₂ u ∈ Aplus
      · have hkc : vertexConnectivity H ≤ FM.cutSize Aplus :=
          cf_rootMGraph_essential_edgeConn hclaw hclosed Aplus hA_e hB_e
        exact le_trans (min_le_left k 6) (by omega)
      · have h3 := hind_cut A (hA_ind_of_no hA_e)
        exact le_trans (min_le_right k 6) (by omega)
  -- Check `no_path`: un-suppress any simple path in `M₂` to a simple path of `≥` length in `rootGraph H`!
  have hno_path : ∀ m : ℕ, IsPkFree H m → M₂.NoSimplePath (m + 1) := by
    intro m hpk L hnd hch
    by_contra hge
    have hlen : m + 1 ≤ L.length := by omega
    -- Expand `L` into a simple path `P` in `rootGraph H` of length `≥ L.length`!
    have hexpand : ∀ (Q : List V₂), Q.Nodup → Q.IsChain (M₂.toSimpleGraph Finset.univ).Adj →
        ∃ P : List (Finset α ⊕ α), Q.length ≤ P.length ∧ P.Nodup ∧ P.IsChain (rootGraph H).Adj ∧
          (∀ w ∈ P, (∃ v ∈ Q, w = v.1) ∨ (FM.deg w = 2 ∧
            ∃ (i : ℕ) (hi : i + 1 < Q.length),
              (FM.toSimpleGraph Finset.univ).Adj w (Q[i]'(by omega)).1 ∧
              (FM.toSimpleGraph Finset.univ).Adj w (Q[i + 1]'hi).1)) ∧
          (∀ (hQ : Q ≠ []) (hP : P ≠ []), P.head hP = (Q.head hQ).1) := by
      intro Q
      induction Q with
      | nil => intro _ _; exact ⟨[], le_rfl, List.nodup_nil, List.isChain_nil, by simp, fun h => (h rfl).elim⟩
      | cons x t ih =>
        intro hQnd hQch
        rw [List.nodup_cons] at hQnd
        cases t with
        | nil =>
          refine ⟨[x.1], le_rfl, List.nodup_singleton x.1, List.isChain_singleton x.1,
            fun w hw => Or.inl ⟨x, by simp, List.mem_singleton.mp hw⟩, fun _ _ => rfl⟩
        | cons y rest =>
          rw [List.isChain_cons_cons] at hQch
          obtain ⟨hxy, htch⟩ := hQch
          obtain ⟨Pt, hPt_len, hPt_nd, hPt_ch, hPt_mem, hPt_head⟩ := ih hQnd.2 htch
          have hPt_ne : Pt ≠ [] := fun h => by simp [h] at hPt_len
          have hx_not_Pt : x.1 ∉ Pt := by
            intro hxPt
            rcases hPt_mem x.1 hxPt with ⟨v, hv, hxv⟩ | ⟨hx2, _⟩
            · exact hQnd.1 (Subtype.ext hxv ▸ hv)
            · have := x.2; omega
          have hheadPt : Pt.head hPt_ne = y.1 := hPt_head (List.cons_ne_nil y rest) hPt_ne
          obtain ⟨e, _, hend⟩ := hxy
          cases e with
          | inl u =>
            have hxyF : (rootGraph H).Adj x.1 y.1 := by
              rw [← cf_rootMGraph_toSimpleGraph hclaw hclosed]
              refine ⟨u.1, Finset.mem_univ _, ?_⟩
              rcases hend with ⟨p1, p2⟩ | ⟨p1, p2⟩
              · exact Or.inl ⟨congrArg Subtype.val p1, congrArg Subtype.val p2⟩
              · exact Or.inr ⟨congrArg Subtype.val p1, congrArg Subtype.val p2⟩
            refine ⟨x.1 :: Pt, by simp only [List.length_cons] at hPt_len ⊢; omega,
              List.nodup_cons.mpr ⟨hx_not_Pt, hPt_nd⟩, ?_, ?_, fun _ _ => rfl⟩
            · cases hPteq : Pt with
              | nil => exact (hPt_ne hPteq).elim
              | cons p0 pt' =>
                have hp0 : p0 = y.1 := by simpa [hPteq] using hheadPt
                exact List.isChain_cons_cons.mpr ⟨hp0 ▸ hxyF, hPteq ▸ hPt_ch⟩
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hwPt
              · exact Or.inl ⟨x, List.mem_cons_self .., rfl⟩
              · rcases hPt_mem w hwPt with ⟨v, hv, rfl⟩ | ⟨hw2, i, hi, ha, hb⟩
                · exact Or.inl ⟨v, List.mem_cons_of_mem x hv, rfl⟩
                · exact Or.inr ⟨hw2, i + 1, by simpa using hi, ha, hb⟩
          | inr z =>
            have hxzF : (FM.toSimpleGraph Finset.univ).Adj x.1 z.1 := by
              have h1 := ((hzSpec z).2.1 _).mpr (Or.inl rfl)
              have h2 := ((hzSpec z).2.1 _).mpr (Or.inr rfl)
              have ho_adj : ∀ u : α, FM.inc u z.1 → (FM.toSimpleGraph Finset.univ).Adj (other u z.1) z.1 := by
                intro u huz; dsimp only [other]
                rcases huz with p | p
                · simp only [p, ↓reduceIte]; exact ⟨u, Finset.mem_univ _, Or.inr ⟨p, rfl⟩⟩
                · have hne : FM.end₁ u ≠ z.1 := fun h => FM.ne u (h.trans p.symm)
                  simp only [hne, ↓reduceIte]; exact ⟨u, Finset.mem_univ _, Or.inl ⟨rfl, p⟩⟩
              rcases hend with ⟨p1, _⟩ | ⟨_, p2⟩
              · rw [← congrArg Subtype.val p1]; exact ho_adj _ h1
              · rw [← congrArg Subtype.val p2]; exact ho_adj _ h2
            have hzyF : (FM.toSimpleGraph Finset.univ).Adj z.1 y.1 := by
              have h1 := ((hzSpec z).2.1 _).mpr (Or.inl rfl)
              have h2 := ((hzSpec z).2.1 _).mpr (Or.inr rfl)
              have ho_adj : ∀ u : α, FM.inc u z.1 → (FM.toSimpleGraph Finset.univ).Adj z.1 (other u z.1) := by
                intro u huz; dsimp only [other]
                rcases huz with p | p
                · simp only [p, ↓reduceIte]; exact ⟨u, Finset.mem_univ _, Or.inl ⟨p, rfl⟩⟩
                · have hne : FM.end₁ u ≠ z.1 := fun h => FM.ne u (h.trans p.symm)
                  simp only [hne, ↓reduceIte]; exact ⟨u, Finset.mem_univ _, Or.inr ⟨rfl, p⟩⟩
              rcases hend with ⟨_, p2⟩ | ⟨p1, _⟩
              · rw [← congrArg Subtype.val p2]; exact ho_adj _ h2
              · rw [← congrArg Subtype.val p1]; exact ho_adj _ h1
            have hz_not_Pt : z.1 ∉ Pt := by
              intro hzPt
              rcases hPt_mem z.1 hzPt with ⟨v, _, hzv⟩ | ⟨_, i, hi, ha, hb⟩
              · have := v.2; rw [← hzv, z.2] at this; omega
              · -- `z` has ONLY 2 neighbors in `FM`, namely `x.1` and `y.1`, so `{Q[i], Q[i+1]} = {x, y}`!
                have hnbr_z : ∀ w : Finset α ⊕ α, (FM.toSimpleGraph Finset.univ).Adj z.1 w → w = x.1 ∨ w = y.1 := by
                  intro w ⟨u, _, hu⟩
                  have huz : FM.inc u z.1 := by rcases hu with ⟨p, _⟩ | ⟨_, p⟩ <;> [exact Or.inl p; exact Or.inr p]
                  have how : other u z.1 = w := by
                    dsimp only [other]
                    rcases hu with ⟨p1, p2⟩ | ⟨p1, p2⟩
                    · simp only [p1, ↓reduceIte, p2]
                    · have hne : w ≠ z.1 := fun h => FM.ne u ((p1.trans h).trans p2.symm)
                      simp only [p1, hne, ↓reduceIte]
                  rcases ((hzSpec z).2.1 u).mp huz with rfl | rfl <;>
                    rcases hend with ⟨p1, p2⟩ | ⟨p1, p2⟩
                  · left; exact how.symm.trans (congrArg Subtype.val p1)
                  · right; exact how.symm.trans (congrArg Subtype.val p1)
                  · right; exact how.symm.trans (congrArg Subtype.val p2)
                  · left; exact how.symm.trans (congrArg Subtype.val p2)
                rcases hnbr_z _ ha with ha_x | ha_y
                · exact hQnd.1 (Subtype.ext ha_x ▸ List.getElem_mem _)
                · rcases hnbr_z _ hb with hb_x | hb_y
                  · exact hQnd.1 (Subtype.ext hb_x ▸ List.getElem_mem _)
                  · have heq_ij : (y :: rest)[i]'(by omega) = (y :: rest)[i + 1]'hi :=
                      Subtype.ext (ha_y.trans hb_y.symm)
                    have := (List.nodup_iff_injective_getElem.mp hQnd.2)
                      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) heq_ij
                    have := congrArg Fin.val this; dsimp at this; omega
            have hxz_ne : x.1 ≠ z.1 := fun h => by have := x.2; rw [h, z.2] at this; omega
            have hxzR : (rootGraph H).Adj x.1 z.1 := by rwa [← cf_rootMGraph_toSimpleGraph hclaw hclosed]
            have hzyR : (rootGraph H).Adj z.1 y.1 := by rwa [← cf_rootMGraph_toSimpleGraph hclaw hclosed]
            refine ⟨x.1 :: z.1 :: Pt, by simp only [List.length_cons] at hPt_len ⊢; omega,
              List.nodup_cons.mpr ⟨by simp [hxz_ne, hx_not_Pt], List.nodup_cons.mpr ⟨hz_not_Pt, hPt_nd⟩⟩,
              ?_, ?_, fun _ _ => rfl⟩
            · cases hPteq : Pt with
              | nil => exact (hPt_ne hPteq).elim
              | cons p0 pt' =>
                have hp0 : p0 = y.1 := by simpa [hPteq] using hheadPt
                exact List.isChain_cons_cons.mpr ⟨hxzR, List.isChain_cons_cons.mpr ⟨hp0 ▸ hzyR, hPteq ▸ hPt_ch⟩⟩
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact Or.inl ⟨x, List.mem_cons_self .., rfl⟩
              · rcases List.mem_cons.mp hw' with rfl | hwPt
                · exact Or.inr ⟨z.2, 0, by simp, hxzF.symm, hzyF⟩
                · rcases hPt_mem w hwPt with ⟨v, hv, rfl⟩ | ⟨hw2, i, hi, ha, hb⟩
                  · exact Or.inl ⟨v, List.mem_cons_of_mem x hv, rfl⟩
                  · exact Or.inr ⟨hw2, i + 1, by simpa using hi, ha, hb⟩
    obtain ⟨P, hPlen, hPnd, hPch, _, _⟩ := hexpand L hnd hch
    exact cf_rootGraph_no_path hclaw hpk hclosed hPnd hPch (by omega)
  -- Check `lift_ham`: `M₂.Supereulerian → H.IsHamiltonian`!
  have hlift_ham : M₂.Supereulerian → H.IsHamiltonian := by
    rintro ⟨S, hSconn, hSeven⟩
    -- Un-suppress `S` to `D : Finset α`!
    let expandEdge : E₂ → Finset α := fun e =>
      match e with
      | Sum.inl u => {u.1}
      | Sum.inr z => {zEdge1 z, zEdge2 z}
    let D : Finset α := S.biUnion expandEdge
    have hdisj_exp : (S : Set E₂).PairwiseDisjoint expandEdge := by
      intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun u h1 h2 => ?_
      cases e₁ with
      | inl u₁ =>
        cases e₂ with
        | inl u₂ =>
          simp only [expandEdge, Finset.mem_singleton] at h1 h2
          exact hne (congrArg Sum.inl (Subtype.ext (h1.symm.trans h2)))
        | inr z₂ =>
          simp only [expandEdge, Finset.mem_singleton, Finset.mem_insert] at h1 h2
          subst h1
          have huz : FM.inc u₁.1 z₂.1 := ((hzSpec z₂).2.1 _).mpr h2
          rcases huz with p | p
          · have := u₁.2.1; rw [p, z₂.2] at this; omega
          · have := u₁.2.2; rw [p, z₂.2] at this; omega
      | inr z₁ =>
        cases e₂ with
        | inl u₂ =>
          simp only [expandEdge, Finset.mem_singleton, Finset.mem_insert] at h1 h2
          subst h2
          have huz : FM.inc u₂.1 z₁.1 := ((hzSpec z₁).2.1 _).mpr h1
          rcases huz with p | p
          · have := u₂.2.1; rw [p, z₁.2] at this; omega
          · have := u₂.2.2; rw [p, z₁.2] at this; omega
        | inr z₂ =>
          simp only [expandEdge, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          have h1z : FM.inc u z₁.1 := ((hzSpec z₁).2.1 u).mpr h1
          have h2z : FM.inc u z₂.1 := ((hzSpec z₂).2.1 u).mpr h2
          have hne_z : z₁.1 ≠ z₂.1 := fun h => hne (congrArg Sum.inr (Subtype.ext h))
          have hsum := hFM_sum u
          rcases h1z with p1 | p1 <;> rcases h2z with p2 | p2
          · exact hne_z (p1.symm.trans p2)
          · rw [p1, p2, z₁.2, z₂.2] at hsum; omega
          · rw [p1, p2, z₁.2, z₂.2] at hsum; omega
          · exact hne_z (p1.symm.trans p2)
    -- Compute `FM.degIn D w` for every `w`!
    have hdegD_V2 : ∀ v : V₂, FM.degIn D v.1 = M₂.degIn S v := by
      intro v
      have hbi : (D.filter fun u : α => FM.end₁ u = v.1 ∨ FM.end₂ u = v.1) =
          S.biUnion fun e => (expandEdge e).filter fun u : α => FM.end₁ u = v.1 ∨ FM.end₂ u = v.1 := by
        ext u
        simp only [D, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨a, ha, hu⟩, hinc⟩; exact ⟨a, ha, hu, hinc⟩
        · rintro ⟨a, ha, hu, hinc⟩; exact ⟨⟨a, ha, hu⟩, hinc⟩
      unfold MGraph.degIn
      rw [hbi, Finset.card_biUnion (fun a ha b hb hab =>
        Finset.disjoint_filter_filter (hdisj_exp ha hb hab))]
      have hterm : ∀ e ∈ S,
          ((expandEdge e).filter fun u : α => FM.end₁ u = v.1 ∨ FM.end₂ u = v.1).card =
          if M₂.end₁ e = v ∨ M₂.end₂ e = v then 1 else 0 := by
        intro e _
        cases e with
        | inl u =>
          dsimp only [expandEdge, M₂]
          rw [Finset.filter_singleton]
          split_ifs with h1 h2 h2'
          · simp
          · exfalso; apply h2; rcases h1 with p | p <;> [exact Or.inl (Subtype.ext p); exact Or.inr (Subtype.ext p)]
          · exfalso; apply h1; rcases h2' with p | p <;> [exact Or.inl (congrArg Subtype.val p); exact Or.inr (congrArg Subtype.val p)]
          · simp
        | inr z =>
          dsimp only [expandEdge, M₂]
          have hinc1_iff : FM.inc (zEdge1 z) v.1 ↔ other (zEdge1 z) z.1 = v.1 := by
            have h1z : FM.inc (zEdge1 z) z.1 := ((hzSpec z).2.1 _).mpr (Or.inl rfl)
            have hzv : z.1 ≠ v.1 := fun h => by have := v.2; rw [← h, z.2] at this; omega
            dsimp only [other, MGraph.inc]
            rcases h1z with p | p
            · simp only [p, ↓reduceIte, hzv, false_or]
            · have hne : FM.end₁ (zEdge1 z) ≠ z.1 := fun h => FM.ne (zEdge1 z) (h.trans p.symm)
              simp only [hne, ↓reduceIte, p, hzv, or_false]
          have hinc2_iff : FM.inc (zEdge2 z) v.1 ↔ other (zEdge2 z) z.1 = v.1 := by
            have h2z : FM.inc (zEdge2 z) z.1 := ((hzSpec z).2.1 _).mpr (Or.inr rfl)
            have hzv : z.1 ≠ v.1 := fun h => by have := v.2; rw [← h, z.2] at this; omega
            dsimp only [other, MGraph.inc]
            rcases h2z with p | p
            · simp only [p, ↓reduceIte, hzv, false_or]
            · have hne : FM.end₁ (zEdge2 z) ≠ z.1 := fun h => FM.ne (zEdge2 z) (h.trans p.symm)
              simp only [hne, ↓reduceIte, p, hzv, or_false]
          rw [Finset.filter_insert, Finset.filter_singleton]
          by_cases h1 : other (zEdge1 z) z.1 = v.1
          · have h2 : other (zEdge2 z) z.1 ≠ v.1 := fun h => (hzSpec z).2.2.1 (h1.trans h.symm)
            have hi1 : FM.end₁ (zEdge1 z) = v.1 ∨ FM.end₂ (zEdge1 z) = v.1 := hinc1_iff.mpr h1
            have hi2 : ¬(FM.end₁ (zEdge2 z) = v.1 ∨ FM.end₂ (zEdge2 z) = v.1) := fun h => h2 (hinc2_iff.mp h)
            have hv1 : (⟨other (zEdge1 z) z.1, by have := (hzSpec z).2.2.2.1; omega⟩ : V₂) = v := Subtype.ext h1
            simp [hi1, hi2, hv1]
          · by_cases h2 : other (zEdge2 z) z.1 = v.1
            · have hi1 : ¬(FM.end₁ (zEdge1 z) = v.1 ∨ FM.end₂ (zEdge1 z) = v.1) := fun h => h1 (hinc1_iff.mp h)
              have hi2 : FM.end₁ (zEdge2 z) = v.1 ∨ FM.end₂ (zEdge2 z) = v.1 := hinc2_iff.mpr h2
              have hv2 : (⟨other (zEdge2 z) z.1, by have := (hzSpec z).2.2.2.2; omega⟩ : V₂) = v := Subtype.ext h2
              simp [hi1, hi2, hv2]
            · have hi1 : ¬(FM.end₁ (zEdge1 z) = v.1 ∨ FM.end₂ (zEdge1 z) = v.1) := fun h => h1 (hinc1_iff.mp h)
              have hi2 : ¬(FM.end₁ (zEdge2 z) = v.1 ∨ FM.end₂ (zEdge2 z) = v.1) := fun h => h2 (hinc2_iff.mp h)
              have hn1 : (⟨other (zEdge1 z) z.1, by have := (hzSpec z).2.2.2.1; omega⟩ : V₂) ≠ v :=
                fun h => h1 (congrArg Subtype.val h)
              have hn2 : (⟨other (zEdge2 z) z.1, by have := (hzSpec z).2.2.2.2; omega⟩ : V₂) ≠ v :=
                fun h => h2 (congrArg Subtype.val h)
              simp [hi1, hi2, hn1, hn2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
    have heven_D : ∀ w : Finset α ⊕ α, Even (FM.degIn D w) := by
      intro w
      by_cases h3 : 3 ≤ FM.deg w
      · rw [hdegD_V2 ⟨w, h3⟩]; exact hSeven ⟨w, h3⟩
      · by_cases h2 : FM.deg w = 2
        · let z : {z : Finset α ⊕ α // FM.deg z = 2} := ⟨w, h2⟩
          by_cases hzS : Sum.inr z ∈ S
          · have hfilt : (D.filter fun u : α => FM.end₁ u = w ∨ FM.end₂ u = w) = {zEdge1 z, zEdge2 z} := by
              ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro ⟨_, hinc⟩; exact ((hzSpec z).2.1 u).mp hinc
              · intro h; refine ⟨Finset.mem_biUnion.mpr ⟨Sum.inr z, hzS, by simp [expandEdge, h]⟩,
                  ((hzSpec z).2.1 u).mpr h⟩
            unfold MGraph.degIn; rw [hfilt, Finset.card_pair (hzSpec z).1]; exact ⟨1, rfl⟩
          · have hfilt : (D.filter fun u : α => FM.end₁ u = w ∨ FM.end₂ u = w) = ∅ := by
              ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro huD hinc
              obtain ⟨e, heS, hue⟩ := Finset.mem_biUnion.mp huD
              cases e with
              | inl u' =>
                have rfl' : u = u'.1 := Finset.mem_singleton.mp hue
                subst rfl'
                rcases hinc with p | p
                · have := u'.2.1; rw [p, h2] at this; omega
                · have := u'.2.2; rw [p, h2] at this; omega
              | inr z' =>
                have h1z : FM.inc u z'.1 := ((hzSpec z').2.1 u).mpr (by simpa [expandEdge] using hue)
                have hz'eq : z' = z := by
                  apply Subtype.ext; change z'.1 = w
                  by_contra hne
                  have hsum := hFM_sum u
                  rcases h1z with p1 | p1 <;> rcases hinc with p2 | p2
                  · exact hne (p1.symm.trans p2)
                  · rw [p1, p2, z'.2, h2] at hsum; omega
                  · rw [p1, p2, z'.2, h2] at hsum; omega
                  · exact hne (p1.symm.trans p2)
                exact hzS (hz'eq ▸ heS)
            unfold MGraph.degIn; rw [hfilt]; exact ⟨0, rfl⟩
        · have hfilt : (D.filter fun u : α => FM.end₁ u = w ∨ FM.end₂ u = w) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro huD hinc
            obtain ⟨e, _, hue⟩ := Finset.mem_biUnion.mp huD
            cases e with
            | inl u' =>
              have rfl' : u = u'.1 := Finset.mem_singleton.mp hue; subst rfl'
              rcases hinc with p | p
              · have := u'.2.1; rw [p] at this; omega
              · have := u'.2.2; rw [p] at this; omega
            | inr z' =>
              have h1z : FM.inc u z'.1 := ((hzSpec z').2.1 u).mpr (by simpa [expandEdge] using hue)
              have hne : z'.1 ≠ w := fun h => h2 (h ▸ z'.2)
              have hsum := hFM_sum u
              rcases h1z with p1 | p1 <;> rcases hinc with p2 | p2
              · exact hne (p1.symm.trans p2)
              · rw [p1, p2, z'.2] at hsum; omega
              · rw [p1, p2, z'.2] at hsum; omega
              · exact hne (p1.symm.trans p2)
          unfold MGraph.degIn; rw [hfilt]; exact ⟨0, rfl⟩
    -- Every `v : V₂` has `1 ≤ FM.degIn D v.1`, and `D` is nonempty, and active vertices of `D` are mutually reachable!
    have hV2_pos : ∀ v : V₂, 1 ≤ FM.degIn D v.1 := by
      intro v
      rw [hdegD_V2 v]
      have : Nontrivial V₂ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v', hv'⟩ := exists_ne v
      obtain ⟨w⟩ := hSconn v v'
      cases w with
      | nil => exact (hv' rfl).elim
      | cons hadj _ =>
        obtain ⟨e, heS, hend⟩ := hadj
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, by
          rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]⟩⟩
    have hDne : D.Nonempty := by
      have : Nonempty V₂ := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v₀⟩ := (inferInstance : Nonempty V₂)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (hV2_pos v₀)
      exact ⟨u, (Finset.mem_filter.mp hu).1⟩
    have hV2_reach : ∀ v₁ v₂ : V₂, (FM.toSimpleGraph D).Reachable v₁.1 v₂.1 := by
      intro v₁ v₂
      obtain ⟨w⟩ := hSconn v₁ v₂
      have hlift : ∀ {a b : V₂} (q : (M₂.toSimpleGraph S).Walk a b),
          (FM.toSimpleGraph D).Reachable a.1 b.1 := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u_w v_w _ hadj _ ih =>
          obtain ⟨e, heS, hend⟩ := hadj
          have hstep : (FM.toSimpleGraph D).Reachable u_w.1 v_w.1 := by
            cases e with
            | inl u =>
              have huD : u.1 ∈ D := Finset.mem_biUnion.mpr ⟨Sum.inl u, heS, by simp [expandEdge]⟩
              exact SimpleGraph.Adj.reachable ⟨u.1, huD, by
                rcases hend with ⟨p1, p2⟩ | ⟨p1, p2⟩
                · exact Or.inl ⟨congrArg Subtype.val p1, congrArg Subtype.val p2⟩
                · exact Or.inr ⟨congrArg Subtype.val p1, congrArg Subtype.val p2⟩⟩
            | inr z =>
              have hu1D : zEdge1 z ∈ D := Finset.mem_biUnion.mpr ⟨Sum.inr z, heS, by simp [expandEdge]⟩
              have hu2D : zEdge2 z ∈ D := Finset.mem_biUnion.mpr ⟨Sum.inr z, heS, by simp [expandEdge]⟩
              have ho_adj : ∀ u ∈ D, FM.inc u z.1 → (FM.toSimpleGraph D).Adj (other u z.1) z.1 := by
                intro u huD huz; dsimp only [other]
                rcases huz with p | p
                · simp only [p, ↓reduceIte]; exact ⟨u, huD, Or.inr ⟨p, rfl⟩⟩
                · have hne : FM.end₁ u ≠ z.1 := fun h => FM.ne u (h.trans p.symm)
                  simp only [hne, ↓reduceIte]; exact ⟨u, huD, Or.inl ⟨rfl, p⟩⟩
              have ha1 : (FM.toSimpleGraph D).Adj (other (zEdge1 z) z.1) z.1 :=
                ho_adj _ hu1D (((hzSpec z).2.1 _).mpr (Or.inl rfl))
              have ha2 : (FM.toSimpleGraph D).Adj (other (zEdge2 z) z.1) z.1 :=
                ho_adj _ hu2D (((hzSpec z).2.1 _).mpr (Or.inr rfl))
              rcases hend with ⟨p1, p2⟩ | ⟨p1, p2⟩
              · rw [← congrArg Subtype.val p1, ← congrArg Subtype.val p2]
                exact ha1.reachable.trans ha2.symm.reachable
              · rw [← congrArg Subtype.val p2, ← congrArg Subtype.val p1]
                exact ha2.reachable.trans ha1.symm.reachable
          exact hstep.trans ih
      exact hlift w
    have hD_conn : ∀ w₁ w₂ : Finset α ⊕ α, 1 ≤ FM.degIn D w₁ → 1 ≤ FM.degIn D w₂ →
        (FM.toSimpleGraph D).Reachable w₁ w₂ := by
      have hto_V2 : ∀ w : Finset α ⊕ α, 1 ≤ FM.degIn D w → ∃ v : V₂, (FM.toSimpleGraph D).Reachable w v.1 := by
        intro w hw
        by_cases h3 : 3 ≤ FM.deg w
        · exact ⟨⟨w, h3⟩, SimpleGraph.Reachable.refl _⟩
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp hw
          obtain ⟨huD, hinc⟩ := Finset.mem_filter.mp hu
          have ho3 : 3 ≤ FM.deg (other u w) := by have := hother_sum u w hinc; omega
          refine ⟨⟨other u w, ho3⟩, SimpleGraph.Adj.reachable ⟨u, huD, ?_⟩⟩
          dsimp only
          rcases hinc with p | p
          · have ho : other u w = FM.end₂ u := by simp [other, p]
            rw [ho]; exact Or.inl ⟨p, rfl⟩
          · have hne : FM.end₁ u ≠ w := fun h => FM.ne u (h.trans p.symm)
            have ho : other u w = FM.end₁ u := by simp [other, hne]
            rw [ho]; exact Or.inr ⟨rfl, p⟩
      intro w₁ w₂ h1 h2
      obtain ⟨v₁, hr1⟩ := hto_V2 w₁ h1
      obtain ⟨v₂, hr2⟩ := hto_V2 w₂ h2
      exact (hr1.trans (hV2_reach v₁ v₂)).trans hr2.symm
    obtain ⟨T⟩ := cf_exists_closedTrail FM hDne heven_D hD_conn
    -- `T.steps.length ≥ 2` (in fact `≥ 3`, since `FM` has no loops or parallel edges!).
    have hL2 : 2 ≤ T.steps.length := by
      have hpos : 1 ≤ T.steps.length := List.length_pos_of_ne_nil T.ne_nil
      by_contra hlt
      have h1 : T.steps.length = 1 := by omega
      have hv := T.valid_step ⟨0, by omega⟩
      have hmod : (0 + 1) % T.steps.length = 0 := by rw [h1]
      simp only [hmod] at hv
      rcases hv with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact FM.ne _ (a1.trans a2.symm)
      · exact FM.ne _ (a2.trans a1.symm)
    -- Every `u : α` has an endpoint in `V₂`, which has `1 ≤ FM.degIn D v.1`, hence appears in `T.steps`!
    have hdom : ∀ u : α, ∃ i : Fin T.steps.length, rootInc H u T.steps[i.1].1 := by
      intro u
      have hv : ∃ v : V₂, rootInc H u v.1 := by
        have hsum := hFM_sum u
        by_cases h1 : 3 ≤ FM.deg (FM.end₁ u)
        · exact ⟨⟨FM.end₁ u, h1⟩, (cf_rootMGraph_inc_iff hclaw hclosed u _).mpr (Or.inl rfl)⟩
        · exact ⟨⟨FM.end₂ u, by omega⟩, (cf_rootMGraph_inc_iff hclaw hclosed u _).mpr (Or.inr rfl)⟩
      obtain ⟨v, huv⟩ := hv
      obtain ⟨e, he⟩ := Finset.card_pos.mp (hV2_pos v)
      obtain ⟨heD, hinc⟩ := Finset.mem_filter.mp he
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp ((T.mem_edges e).mpr heD)
      obtain ⟨idx, hidx, hpidx⟩ := List.getElem_of_mem hp
      have hval := T.valid_step ⟨idx, hidx⟩
      dsimp only at hval
      have heeq : T.steps[idx].2 = e := by rw [hpidx]; exact hpe
      rw [heeq] at hval
      set nxt : Fin T.steps.length := ⟨(idx + 1) % T.steps.length, Nat.mod_lt _ (by omega)⟩
      rcases hval with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hinc with hw1 | hw2
      · exact ⟨⟨idx, hidx⟩, (a1.symm.trans hw1) ▸ huv⟩
      · exact ⟨nxt, (a2.symm.trans hw2) ▸ huv⟩
      · exact ⟨nxt, (a2.symm.trans hw1) ▸ huv⟩
      · exact ⟨⟨idx, hidx⟩, (a1.symm.trans hw2) ▸ huv⟩
    exact cf_isHamiltonian_of_domTrail hcardH hclaw hclosed T hL2 hdom
  exact
    { V₂ := V₂
      E₂ := E₂
      M := M₂
      card_ge_two := hcard_V2
      min_deg := fun v => by rw [hdeg_M2 v]; exact hdegF1_ge v.1 v.2
      edge_deg_sum := hedge_sum
      cut_ge := hcut_ge
      no_path := hno_path
      lift_ham := hlift_ham }

/-! ### Section 4: Unconditional Zhan–Ryjáček `κ ≥ 7` Hamiltonicity of Claw-Free Graphs -/

/-- **Zhan–Ryjáček Core Discharging (`κ ≥ 7`)**: any core multigraph `F₂` with `δ ≥ 3`,
edge-degree-sum `≥ 9`, and multi-vertex non-cobipartite cuts `≥ 6` satisfies the Nash-Williams–Tutte
partition condition `2 * (|P| - 1) ≤ e(P)` and is therefore supereulerian. -/
private lemma cf_supereulerian_of_zhan_deg {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (hcard2 : 2 ≤ Fintype.card V)
    (hmin : ∀ v : V, 3 ≤ M.deg v)
    (hsum : ∀ e : E, 9 ≤ M.deg (M.end₁ e) + M.deg (M.end₂ e))
    (hcut6 : ∀ A : Finset V, 2 ≤ A.card → (∃ e : E, M.end₁ e ∉ A ∧ M.end₂ e ∉ A) → 6 ≤ M.cutSize A) :
    M.Supereulerian := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpart : ∀ φ : V → V, 2 * ((Finset.univ.image φ).card - 1) ≤ M.crossCount φ := by
    intro φ
    set C : Finset V := Finset.univ.image φ
    by_cases hp1 : C.card ≤ 1
    · omega
    have hp2 : 2 ≤ C.card := by omega
    let U (c : V) : Finset V := Finset.univ.filter fun v : V => φ v = c
    have hU_ne : ∀ c ∈ C, (U c).Nonempty := by
      intro c hc; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
    -- Case A: some part `U c` has its complement `univ \ U c` independent in `M`!
    by_cases hcoind : ∃ c ∈ C, ∀ e : E, ¬(M.end₁ e ∉ U c ∧ M.end₂ e ∉ U c)
    · obtain ⟨c₀, hc₀C, hind⟩ := hcoind
      set W := Finset.univ \ U c₀
      have hW_card : C.card - 1 ≤ W.card := by
        have hsub : (C.erase c₀).image (fun c => if h : (U c).Nonempty then h.choose else c₀) ⊆ W := by
          intro v hv
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hne, hcC⟩ := Finset.mem_erase.mp hc
          have hne' := hU_ne c hcC
          simp only [hne', ↓reduceDIte]
          have hmem := hne'.choose_spec
          have hφ : φ hne'.choose = c := (Finset.mem_filter.mp hmem).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hne (hφ.symm.trans (Finset.mem_filter.mp h).2)⟩
        have hinj : Set.InjOn (fun c => if h : (U c).Nonempty then h.choose else c₀) (C.erase c₀) := by
          intro c₁ hc₁ c₂ hc₂ heq
          have h1 := hU_ne c₁ (Finset.mem_of_mem_erase hc₁)
          have h2 := hU_ne c₂ (Finset.mem_of_mem_erase hc₂)
          simp only [h1, h2, ↓reduceDIte] at heq
          have p1 : φ h1.choose = c₁ := (Finset.mem_filter.mp h1.choose_spec).2
          have p2 : φ h2.choose = c₂ := (Finset.mem_filter.mp h2.choose_spec).2
          rw [← p1, ← p2, heq]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hc₀C] at hle
        exact hle
      have hbi_sub : W.biUnion (fun v => Finset.univ.filter fun e : E => M.end₁ e = v ∨ M.end₂ e = v) ⊆
          Finset.univ.filter fun e : E => φ (M.end₁ e) ≠ φ (M.end₂ e) := by
        intro e he
        obtain ⟨v, hvW, hvinc⟩ := Finset.mem_biUnion.mp he
        have hv_not : v ∉ U c₀ := (Finset.mem_sdiff.mp hvW).2
        have hvφ : φ v ≠ c₀ := fun h => hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
        rcases (Finset.mem_filter.mp hvinc).2 with h1 | h2
        · have h2in : M.end₂ e ∈ U c₀ := by by_contra h; exact hind e ⟨h1.symm ▸ hv_not, h⟩
          have h2φ : φ (M.end₂ e) = c₀ := (Finset.mem_filter.mp h2in).2
          rw [h1, h2φ]; exact hvφ
        · have h1in : M.end₁ e ∈ U c₀ := by by_contra h; exact hind e ⟨h, h2.symm ▸ hv_not⟩
          have h1φ : φ (M.end₁ e) = c₀ := (Finset.mem_filter.mp h1in).2
          rw [h2, h1φ]; exact hvφ.symm
      have hdisj_bi : (W : Set V).PairwiseDisjoint
          (fun v => Finset.univ.filter fun e : E => M.end₁ e = v ∨ M.end₂ e = v) := by
        intro v₁ hv₁ v₂ hv₂ hne
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        have hn1 : v₁ ∉ U c₀ := (Finset.mem_sdiff.mp hv₁).2
        have hn2 : v₂ ∉ U c₀ := (Finset.mem_sdiff.mp hv₂).2
        rcases h1' with p1 | p1 <;> rcases h2' with p2 | p2
        · exact hne (p1.symm.trans p2)
        · exact hind e ⟨p1.symm ▸ hn1, p2.symm ▸ hn2⟩
        · exact hind e ⟨p2.symm ▸ hn2, p1.symm ▸ hn1⟩
        · exact hne (p1.symm.trans p2)
      have hcross_ge : 3 * W.card ≤ M.crossCount φ := by
        calc 3 * W.card = ∑ _ ∈ W, 3 := by simp [Nat.mul_comm]
          _ ≤ ∑ v ∈ W, M.deg v := Finset.sum_le_sum fun v _ => hmin v
          _ = (W.biUnion fun v => Finset.univ.filter fun e : E => M.end₁ e = v ∨ M.end₂ e = v).card :=
              (Finset.card_biUnion hdisj_bi).symm
          _ ≤ M.crossCount φ := Finset.card_le_card hbi_sub
      omega
    · -- Case B: every multi-vertex part `U c` has `M.cutSize (U c) ≥ 6`!
      push Not at hcoind
      have hcut_ge6_multi : ∀ c ∈ C, 2 ≤ (U c).card → 6 ≤ M.cutSize (U c) :=
        fun c hc h2 => hcut6 (U c) h2 (hcoind c hc)
      -- Classify every color `c ∈ C` into `0` (`P₃`), `1` (`P₄`), `2` (`Q₅`), `3` (`Q₆`)!
      let cls (c : V) : Fin 4 :=
        if (U c).card = 1 ∧ M.cutSize (U c) = 3 then 0
        else if (U c).card = 1 ∧ M.cutSize (U c) = 4 then 1
        else if (U c).card = 1 ∧ M.cutSize (U c) = 5 then 2
        else 3
      have hcut_sing : ∀ (c : V) (v : V), U c = {v} → M.cutSize (U c) = M.deg v := by
        intro c v hEq
        unfold MGraph.cutSize MGraph.deg MGraph.degIn
        congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hEq, Finset.mem_singleton]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact Or.inl h1; exact Or.inr h2]
        · rintro (h1 | h2)
          · exact Or.inl ⟨h1, fun h => M.ne e (h1.trans h.symm)⟩
          · exact Or.inr ⟨fun h => M.ne e (h.trans h2.symm), h2⟩
      have hdeg_of_cls_lt3 : ∀ (v : V), cls (φ v) ≠ 3 →
          (cls (φ v) = 0 ∧ M.deg v = 3) ∨
          (cls (φ v) = 1 ∧ M.deg v = 4) ∨
          (cls (φ v) = 2 ∧ M.deg v = 5) := by
        intro v hne3
        have hvU : v ∈ U (φ v) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
        have hsing : (U (φ v)).card = 1 → U (φ v) = {v} := fun h1 => by
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
          have : v = w := Finset.mem_singleton.mp (hw ▸ hvU)
          exact this ▸ hw
        dsimp only [cls] at hne3 ⊢
        split_ifs at hne3 ⊢ with h0 h1 h2
        · exact Or.inl ⟨rfl, by rw [← hcut_sing _ v (hsing h0.1)]; exact h0.2⟩
        · exact Or.inr (Or.inl ⟨rfl, by rw [← hcut_sing _ v (hsing h1.1)]; exact h1.2⟩)
        · exact Or.inr (Or.inr ⟨rfl, by rw [← hcut_sing _ v (hsing h2.1)]; exact h2.2⟩)
        · exact (hne3 rfl).elim
      have hcut_cls : ∀ c ∈ C,
          (cls c = 0 → M.cutSize (U c) = 3) ∧
          (cls c = 1 → M.cutSize (U c) = 4) ∧
          (cls c = 2 → M.cutSize (U c) = 5) ∧
          (cls c = 3 → 6 ≤ M.cutSize (U c)) := by
        intro c hcC
        dsimp only [cls]
        split_ifs with h0 h1 h2
        · exact ⟨fun _ => h0.2, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
        · exact ⟨(fun h => by cases h), fun _ => h1.2, (fun h => by cases h), (fun h => by cases h)⟩
        · exact ⟨(fun h => by cases h), (fun h => by cases h), fun _ => h2.2, (fun h => by cases h)⟩
        · refine ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), fun _ => ?_⟩
          by_cases hcard1 : (U c).card = 1
          · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
            rw [hcut_sing c v hv] at h0 h1 h2 ⊢
            have hm := hmin v
            have hn3 : M.deg v ≠ 3 := fun h => h0 ⟨hcard1, h⟩
            have hn4 : M.deg v ≠ 4 := fun h => h1 ⟨hcard1, h⟩
            have hn5 : M.deg v ≠ 5 := fun h => h2 ⟨hcard1, h⟩
            omega
          · have hpos := Finset.card_pos.mpr (hU_ne c hcC)
            exact hcut_ge6_multi c hcC (by omega)
      -- Count parts in each class and crossing edges between classes!
      let P (i : Fin 4) : Finset V := C.filter fun c => cls c = i
      let Cross : Finset E := Finset.univ.filter fun e : E => φ (M.end₁ e) ≠ φ (M.end₂ e)
      let E_pair (i j : Fin 4) : Finset E := Cross.filter fun e =>
        (cls (φ (M.end₁ e)) = i ∧ cls (φ (M.end₂ e)) = j) ∨
        (cls (φ (M.end₁ e)) = j ∧ cls (φ (M.end₂ e)) = i)
      -- Forbidden edge classes from `M.deg (end₁ e) + M.deg (end₂ e) ≥ 9`!
      have hforbid : ∀ e ∈ Cross,
          ¬(cls (φ (M.end₁ e)) = 0 ∧ cls (φ (M.end₂ e)) = 0) ∧
          ¬(cls (φ (M.end₁ e)) = 0 ∧ cls (φ (M.end₂ e)) = 1) ∧
          ¬(cls (φ (M.end₁ e)) = 1 ∧ cls (φ (M.end₂ e)) = 0) ∧
          ¬(cls (φ (M.end₁ e)) = 1 ∧ cls (φ (M.end₂ e)) = 1) ∧
          ¬(cls (φ (M.end₁ e)) = 0 ∧ cls (φ (M.end₂ e)) = 2) ∧
          ¬(cls (φ (M.end₁ e)) = 2 ∧ cls (φ (M.end₂ e)) = 0) := by
        intro e _
        have h9 := hsum e
        have hd1 : ∀ (i : Fin 4), i ≠ 3 → cls (φ (M.end₁ e)) = i →
            M.deg (M.end₁ e) = i.1 + 3 := fun i hi hc => by
          rcases hdeg_of_cls_lt3 (M.end₁ e) (hc.symm ▸ hi) with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;>
            · rw [hc] at p; subst p; exact q
        have hd2 : ∀ (j : Fin 4), j ≠ 3 → cls (φ (M.end₂ e)) = j →
            M.deg (M.end₂ e) = j.1 + 3 := fun j hj hc => by
          rcases hdeg_of_cls_lt3 (M.end₂ e) (hc.symm ▸ hj) with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;>
            · rw [hc] at p; subst p; exact q
        refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_,
                fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
        · have := hd1 0 (by decide) a; have := hd2 0 (by decide) b; omega
        · have := hd1 0 (by decide) a; have := hd2 1 (by decide) b; omega
        · have := hd1 1 (by decide) a; have := hd2 0 (by decide) b; omega
        · have := hd1 1 (by decide) a; have := hd2 1 (by decide) b; omega
        · have := hd1 0 (by decide) a; have := hd2 2 (by decide) b; omega
        · have := hd1 2 (by decide) a; have := hd2 0 (by decide) b; omega
      -- Double-counting helper: `∑ c ∈ P i, M.cutSize (U c) = 2 * (E_pair i i).card + ∑ j ≠ i, (E_pair i j).card`!
      have hsum_cut : ∀ i : Fin 4,
          ∑ c ∈ P i, M.cutSize (U c) =
            2 * (E_pair i i).card + ∑ j ∈ (Finset.univ.erase i), (E_pair i j).card := by
        intro i
        -- Rewrite LHS as sum over `e ∈ Cross` of `((if cls(φ(end₁ e)) = i then 1 else 0) + (if cls(φ(end₂ e)) = i then 1 else 0))`!
        have hlhs : ∑ c ∈ P i, M.cutSize (U c) =
            ∑ e ∈ Cross, ((if cls (φ (M.end₁ e)) = i then 1 else 0) +
              (if cls (φ (M.end₂ e)) = i then 1 else 0)) := by
          have h1 : ∀ c ∈ P i, M.cutSize (U c) =
              ∑ e ∈ Cross, ((if φ (M.end₁ e) = c then 1 else 0) + (if φ (M.end₂ e) = c then 1 else 0)) := by
            intro c _
            unfold MGraph.cutSize
            have hdisj_e : Disjoint (Cross.filter fun e => φ (M.end₁ e) = c)
                (Cross.filter fun e => φ (M.end₂ e) = c) := by
              refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
                ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
            have hfilt_eq : (Finset.univ.filter fun e : E =>
                (M.end₁ e ∈ U c ∧ M.end₂ e ∉ U c) ∨ (M.end₁ e ∉ U c ∧ M.end₂ e ∈ U c)) =
                (Cross.filter fun e => φ (M.end₁ e) = c) ∪ (Cross.filter fun e => φ (M.end₂ e) = c) := by
              ext e; simp only [Cross, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact Or.inl ⟨by rw [h1]; exact Ne.symm h2, h1⟩
                · exact Or.inr ⟨by rw [h2]; exact h1, h2⟩
              · rintro (⟨hne, h1⟩ | ⟨hne, h2⟩)
                · exact Or.inl ⟨h1, fun h => hne (h1.trans h.symm)⟩
                · exact Or.inr ⟨fun h => hne (h.trans h2.symm), h2⟩
            rw [hfilt_eq, Finset.card_union_of_disjoint hdisj_e, Finset.sum_add_distrib,
              ← Finset.card_filter, ← Finset.card_filter]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_add_distrib]
          have hpick : ∀ v : V,
              (∑ c ∈ P i, if φ v = c then 1 else 0) = if cls (φ v) = i then 1 else 0 := by
            intro v
            by_cases hc : cls (φ v) = i
            · simp only [hc, ↓reduceIte]
              have hmem : φ v ∈ P i := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φ (Finset.mem_univ v), hc⟩
              rw [Finset.sum_eq_single (φ v)]
              · simp
              · intro c _ hne; simp [Ne.symm hne]
              · intro h; exact (h hmem).elim
            · simp only [hc, ↓reduceIte]
              refine Finset.sum_eq_zero fun c hcP => ?_
              have hne : φ v ≠ c := fun h => hc (h ▸ (Finset.mem_filter.mp hcP).2)
              simp [hne]
          rw [hpick (M.end₁ e), hpick (M.end₂ e)]
        have hrhs : 2 * (E_pair i i).card + ∑ j ∈ (Finset.univ.erase i), (E_pair i j).card =
            ∑ e ∈ Cross, ((if cls (φ (M.end₁ e)) = i then 1 else 0) +
              (if cls (φ (M.end₂ e)) = i then 1 else 0)) := by
          have hpair_ii : 2 * (E_pair i i).card =
              ∑ e ∈ Cross, if cls (φ (M.end₁ e)) = i ∧ cls (φ (M.end₂ e)) = i then 2 else 0 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
            congr 2; ext e; simp [E_pair]
          have hpair_ij : ∀ j ∈ Finset.univ.erase i, (E_pair i j).card =
              ∑ e ∈ Cross, if (cls (φ (M.end₁ e)) = i ∧ cls (φ (M.end₂ e)) = j) ∨
                (cls (φ (M.end₁ e)) = j ∧ cls (φ (M.end₂ e)) = i) then 1 else 0 := by
            intro j _; rw [Finset.card_filter]
          rw [hpair_ii, Finset.sum_congr rfl hpair_ij, Finset.sum_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h1 : cls (φ (M.end₁ e)) = i <;> by_cases h2 : cls (φ (M.end₂ e)) = i
          · simp only [h1, h2, and_self, ↓reduceIte, true_and, and_true]
            have h0 : ∑ j ∈ Finset.univ.erase i, (if i = j ∨ i = j then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_erase.mp hj).1.symm]
            rw [h0]
          · simp only [h1, h2, and_false, ↓reduceIte, Nat.zero_add, Nat.add_zero]
            rw [Finset.sum_eq_single (cls (φ (M.end₂ e)))]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩)).elim
          · simp only [h1, h2, false_and, ↓reduceIte, Nat.zero_add]
            rw [Finset.sum_eq_single (cls (φ (M.end₁ e)))]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩)).elim
          · simp only [h1, h2, false_and, and_false, or_self, ↓reduceIte, Nat.zero_add, Finset.sum_const_zero]
        rw [hlhs, hrhs]
      -- Set up the 6 nonzero crossing-edge counts and 4 part counts!
      set p3 := (P 0).card
      set p4 := (P 1).card
      set q5 := (P 2).card
      set q6 := (P 3).card
      set e36 := (E_pair 0 3).card
      set e45 := (E_pair 1 2).card
      set e46 := (E_pair 1 3).card
      set e55 := (E_pair 2 2).card
      set e56 := (E_pair 2 3).card
      set e66 := (E_pair 3 3).card
      have hE_symm : ∀ i j : Fin 4, E_pair i j = E_pair j i := fun i j => by
        ext e; simp only [E_pair, Finset.mem_filter]; tauto
      have hzero : (E_pair 0 0).card = 0 ∧ (E_pair 0 1).card = 0 ∧ (E_pair 1 1).card = 0 ∧
          (E_pair 0 2).card = 0 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h; exact (hforbid e he).1 (by tauto)
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h; rcases h with h | h
          · exact (hforbid e he).2.1 h
          · exact (hforbid e he).2.2.1 h
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h; exact (hforbid e he).2.2.2.1 (by tauto)
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h; rcases h with h | h
          · exact (hforbid e he).2.2.2.2.1 h
          · exact (hforbid e he).2.2.2.2.2 h
      have hC_sum : C.card = p3 + p4 + q5 + q6 := by
        have hfib : C.card = ∑ i : Fin 4, (P i).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext c; simp [P]
          · intro i _ j _ hij
            exact Finset.disjoint_left.mpr fun c h1 h2 =>
              hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hfib, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, or_self, not_false_eq_true]
        omega
      have hfin_er0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
      have hfin_er1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
      have hfin_er2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
      have hfin_er3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
      have heq0 : 3 * p3 = e36 := by
        have hs := hsum_cut 0
        have hl : ∑ c ∈ P 0, M.cutSize (U c) = 3 * p3 := by
          calc ∑ c ∈ P 0, M.cutSize (U c) = ∑ _ ∈ P 0, 3 :=
                Finset.sum_congr rfl fun c hc => (hcut_cls c (Finset.mem_filter.mp hc).1).1 (Finset.mem_filter.mp hc).2
            _ = 3 * p3 := by simp [p3, Nat.mul_comm]
        rw [hl, hfin_er0] at hs
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at hs
        omega
      have heq1 : 4 * p4 = e45 + e46 := by
        have hs := hsum_cut 1
        have hl : ∑ c ∈ P 1, M.cutSize (U c) = 4 * p4 := by
          calc ∑ c ∈ P 1, M.cutSize (U c) = ∑ _ ∈ P 1, 4 :=
                Finset.sum_congr rfl fun c hc => (hcut_cls c (Finset.mem_filter.mp hc).1).2.1 (Finset.mem_filter.mp hc).2
            _ = 4 * p4 := by simp [p4, Nat.mul_comm]
        rw [hl, hfin_er1] at hs
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, or_self, not_false_eq_true, hE_symm 1 0] at hs
        omega
      have heq2 : 5 * q5 = 2 * e55 + e45 + e56 := by
        have hs := hsum_cut 2
        have hl : ∑ c ∈ P 2, M.cutSize (U c) = 5 * q5 := by
          calc ∑ c ∈ P 2, M.cutSize (U c) = ∑ _ ∈ P 2, 5 :=
                Finset.sum_congr rfl fun c hc => (hcut_cls c (Finset.mem_filter.mp hc).1).2.2.1 (Finset.mem_filter.mp hc).2
            _ = 5 * q5 := by simp [q5, Nat.mul_comm]
        rw [hl, hfin_er2] at hs
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, or_self, not_false_eq_true, hE_symm 2 0, hE_symm 2 1] at hs
        omega
      have hge3 : 6 * q6 ≤ 2 * e66 + e36 + e46 + e56 := by
        have hs := hsum_cut 3
        have hl : 6 * q6 ≤ ∑ c ∈ P 3, M.cutSize (U c) := by
          calc 6 * q6 = ∑ _ ∈ P 3, 6 := by simp [q6, Nat.mul_comm]
            _ ≤ ∑ c ∈ P 3, M.cutSize (U c) :=
                Finset.sum_le_sum fun c hc => (hcut_cls c (Finset.mem_filter.mp hc).1).2.2.2 (Finset.mem_filter.mp hc).2
        rw [hfin_er3] at hs
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          Fin.reduceEq, or_self, not_false_eq_true, hE_symm 3 0, hE_symm 3 1, hE_symm 3 2] at hs
        omega
      have hcross_eq : M.crossCount φ = e36 + e45 + e46 + e55 + e56 + e66 := by
        have hU_cross : Cross = E_pair 0 3 ∪ E_pair 1 2 ∪ E_pair 1 3 ∪ E_pair 2 2 ∪ E_pair 2 3 ∪ E_pair 3 3 := by
          ext e
          simp only [Finset.mem_union, E_pair, Finset.mem_filter]
          constructor
          · intro he
            have hf := hforbid e he
            generalize h1 : cls (φ (M.end₁ e)) = c1
            generalize h2 : cls (φ (M.end₂ e)) = c2
            rw [h1, h2] at hf
            have hc12 :
                (c1 = 0 ∧ c2 = 3 ∨ c1 = 3 ∧ c2 = 0) ∨
                (c1 = 1 ∧ c2 = 2 ∨ c1 = 2 ∧ c2 = 1) ∨
                (c1 = 1 ∧ c2 = 3 ∨ c1 = 3 ∧ c2 = 1) ∨
                (c1 = 2 ∧ c2 = 2) ∨
                (c1 = 2 ∧ c2 = 3 ∨ c1 = 3 ∧ c2 = 2) ∨
                (c1 = 3 ∧ c2 = 3) := by
              clear * - hf; revert hf; revert c1 c2; decide
            rcases hc12 with h | h | h | h | h | h
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨he, h⟩))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨he, h⟩))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨he, h⟩)))
            · exact Or.inl (Or.inl (Or.inr ⟨he, Or.inl h⟩))
            · exact Or.inl (Or.inr ⟨he, h⟩)
            · exact Or.inr ⟨he, Or.inl h⟩
          · rintro (((((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        have hdisj_pair : ∀ (i₁ j₁ i₂ j₂ : Fin 4),
            i₁ ≤ j₁ → i₂ ≤ j₂ → (i₁, j₁) ≠ (i₂, j₂) → Disjoint (E_pair i₁ j₁) (E_pair i₂ j₂) := by
          intro i₁ j₁ i₂ j₂ h1 h2 hne
          refine Finset.disjoint_left.mpr fun e ha hb => ?_
          have pa := (Finset.mem_filter.mp ha).2
          have pb := (Finset.mem_filter.mp hb).2
          rcases pa with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases pb with ⟨b1, b2⟩ | ⟨b1, b2⟩
          · exact hne (Prod.ext (a1.symm.trans b1) (a2.symm.trans b2))
          · have e1 : i₁ = j₂ := a1.symm.trans b1
            have e2 : j₁ = i₂ := a2.symm.trans b2
            have h1' : i₁.1 ≤ j₁.1 := h1
            have h2' : i₂.1 ≤ j₂.1 := h2
            have he1 : i₁.1 = j₂.1 := congrArg Fin.val e1
            have he2 : j₁.1 = i₂.1 := congrArg Fin.val e2
            have hi : i₁ = i₂ := Fin.ext (by omega)
            have hj : j₁ = j₂ := Fin.ext (by omega)
            exact hne (Prod.ext hi hj)
          · have e1 : j₁ = i₂ := a1.symm.trans b1
            have e2 : i₁ = j₂ := a2.symm.trans b2
            have h1' : i₁.1 ≤ j₁.1 := h1
            have h2' : i₂.1 ≤ j₂.1 := h2
            have he1 : j₁.1 = i₂.1 := congrArg Fin.val e1
            have he2 : i₁.1 = j₂.1 := congrArg Fin.val e2
            have hi : i₁ = i₂ := Fin.ext (by omega)
            have hj : j₁ = j₂ := Fin.ext (by omega)
            exact hne (Prod.ext hi hj)
          · exact hne (Prod.ext (a2.symm.trans b2) (a1.symm.trans b1))
        change Cross.card = _
        rw [hU_cross]
        rw [Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨⟨⟨hdisj_pair 0 3 3 3 (by decide) (by decide) (by decide),
            hdisj_pair 1 2 3 3 (by decide) (by decide) (by decide)⟩,
            hdisj_pair 1 3 3 3 (by decide) (by decide) (by decide)⟩,
            hdisj_pair 2 2 3 3 (by decide) (by decide) (by decide)⟩,
            hdisj_pair 2 3 3 3 (by decide) (by decide) (by decide)⟩)]
        rw [Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨⟨hdisj_pair 0 3 2 3 (by decide) (by decide) (by decide),
            hdisj_pair 1 2 2 3 (by decide) (by decide) (by decide)⟩,
            hdisj_pair 1 3 2 3 (by decide) (by decide) (by decide)⟩,
            hdisj_pair 2 2 2 3 (by decide) (by decide) (by decide)⟩)]
        rw [Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨hdisj_pair 0 3 2 2 (by decide) (by decide) (by decide),
            hdisj_pair 1 2 2 2 (by decide) (by decide) (by decide)⟩,
            hdisj_pair 1 3 2 2 (by decide) (by decide) (by decide)⟩)]
        rw [Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨hdisj_pair 0 3 1 3 (by decide) (by decide) (by decide),
            hdisj_pair 1 2 1 3 (by decide) (by decide) (by decide)⟩)]
        rw [Finset.card_union_of_disjoint (hdisj_pair 0 3 1 2 (by decide) (by decide) (by decide))]
      -- `15 * crossCount ≥ 30 * C.card > 30 * (C.card - 1)`!
      omega
  obtain ⟨T₁, T₂, hF₁, hC₁, hF₂, hC₂, hdisj⟩ := cf_exists_two_spanningTrees M hpart
  obtain ⟨S, hSconn, hSodd⟩ :=
    cf_collapsible_of_two_spanningTrees M hF₁ hC₁ hF₂ hC₂ hdisj ∅ ⟨0, rfl⟩
  exact ⟨S, hSconn, fun v => Nat.not_odd_iff_even.mp (by simpa using hSodd v)⟩

/-- **Unconditional Zhan–Ryjáček (1991/1997) Theorem**: every 7-connected finite claw-free simple
graph is Hamiltonian (no induced-tree bound required). -/
theorem clawFree_sevenConnected_isHamiltonian
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h7 : 7 ≤ vertexConnectivity G)
    (hclaw : IsClawFree G) :
    G.IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) (by omega)
  have hmain : ∀ m : ℕ, ∀ H : SimpleGraph α, missingPairs H = m →
      7 ≤ vertexConnectivity H → IsClawFree H → H.IsHamiltonian := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro H hm h7H hclawH
      by_cases hex : ∃ v : α, IsEligible H v
      · obtain ⟨v, hconn, hnc⟩ := hex
        have hlt : missingPairs (localComplete H v) < m := hm ▸ missingPairs_localComplete_lt hnc
        have hham' : (localComplete H v).IsHamiltonian :=
          ih _ hlt (localComplete H v) rfl
            (le_trans h7H (vertexConnectivity_localComplete H v))
            (isClawFree_localComplete v hclawH)
        exact isHamiltonian_of_localComplete hcard hclawH hconn hham'
      · push Not at hex
        by_cases hstar : ∃ w : Finset α ⊕ α, ∀ u : α, (cf_rootMGraph H hclawH hex).inc u w
        · exact cf_isHamiltonian_of_rootStar hcard hclawH hex hstar
        · push Not at hstar
          let C := cf_buildCoreF2 H hclawH hex 7 (by omega) h7H hstar
          have hsup : C.M.Supereulerian :=
            cf_supereulerian_of_zhan_deg C.M C.card_ge_two C.min_deg C.edge_deg_sum
              (fun A hA2 hB => by simpa using (C.cut_ge A).2 hA2 hB)
          exact C.lift_ham hsup
  exact hmain (missingPairs G) G rfl h7 hclaw

/-! ### Section 5: Collapsible Reduction of 3-Edge-Connected `P₁₀`-Free Multigraphs -/

/-! #### Simple-Cycle Utilities and Reduced-Graph Sparsity -/

/-- A simple cycle of length `≥ 3` in a simple graph `G`. -/
private def IsSimpleCycle {V : Type*} (G : SimpleGraph V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧
  ∀ i : Fin C.length, G.Adj C[i.1] (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)))

private lemma cf_cycle_isChain {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) : C.IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hv := hC.2.2 ⟨i, by omega⟩
  have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi
  simpa only [hmod] using hv

private lemma cf_isSimpleCycle_of_chain {V : Type*} {G : SimpleGraph V} {C : List V}
    (h3 : 3 ≤ C.length) (hnd : C.Nodup) (hch : C.IsChain G.Adj)
    (hclose : G.Adj (C.getLast (fun h => by simp [h] at h3))
      (C.head (fun h => by simp [h] at h3))) :
    IsSimpleCycle G C := by
  refine ⟨h3, hnd, fun i => ?_⟩
  by_cases hlt : i.1 + 1 < C.length
  · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
    simpa only [hmod] using List.isChain_iff_getElem.mp hch i.1 hlt
  · have hi_eq : i.1 = C.length - 1 := by omega
    have hmod : (i.1 + 1) % C.length = 0 := by
      rw [show i.1 + 1 = C.length by omega, Nat.mod_self]
    have hne : C ≠ [] := fun h => by simp [h] at h3
    have h1 : C[i.1]'i.2 = C.getLast hne := by
      rw [List.getLast_eq_getElem hne]; congr 1
    have h2 : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C.head hne := by
      rw [List.head_eq_getElem_zero hne]; congr 1
    rw [h1, h2]; exact hclose

private lemma cf_cycle_rotate {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) (k : ℕ) (hk : k < C.length) :
    IsSimpleCycle G (C.drop k ++ C.take k) := by
  let L := C.length
  have hL3 : 3 ≤ L := hC.1
  have hlen : (C.drop k ++ C.take k).length = L := by
    simp only [List.length_append, List.length_drop, List.length_take]; omega
  have hperm : (C.drop k ++ C.take k).Perm C :=
    List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hget : ∀ (j : ℕ) (hj : j < (C.drop k ++ C.take k).length),
      (C.drop k ++ C.take k)[j]'hj = C[(j + k) % L]'(Nat.mod_lt _ (by omega)) := by
    intro j hj
    by_cases hlt : j < L - k
    · rw [List.getElem_append_left (by simp only [List.length_drop]; omega)]
      simp only [List.getElem_drop]
      congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [List.getElem_append_right (by simp only [List.length_drop]; omega)]
      simp only [List.length_drop, List.getElem_take]
      congr 1
      rw [show j + k = (j - (L - k)) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, hperm.nodup_iff.mpr hC.2.1, fun i => ?_⟩
  rw [hget i.1 i.2, hget ((i.1 + 1) % _) (Nat.mod_lt _ (by omega))]
  have h1 : (i.1 + 1) % (C.drop k ++ C.take k).length = (i.1 + 1) % L :=
    congrArg ((i.1 + 1) % ·) hlen
  have hmod : (((i.1 + 1) % (C.drop k ++ C.take k).length) + k) % L =
      (((i.1 + k) % L) + 1) % L := by
    rw [h1, Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  have hv := hC.2.2 ⟨(i.1 + k) % L, Nat.mod_lt _ (by omega)⟩
  simpa only [hmod] using hv

private lemma cf_isChain_reverse {V : Type*} {G : SimpleGraph V} :
    ∀ {L : List V}, L.IsChain G.Adj → L.reverse.IsChain G.Adj
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    have hrec := cf_isChain_reverse hc.2
    rw [List.reverse_cons]
    refine List.IsChain.append hrec (List.isChain_singleton a) ?_
    intro x hx y hy
    simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hy
    subst hy
    rw [List.getLast?_reverse, List.head?_cons] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hc.1.symm

/-- A spanning simple cycle in a simple multigraph `M` yields `M.Supereulerian`. -/
private lemma cf_supereulerian_of_hamCycle {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E)
    {C : List V} (hC : IsSimpleCycle (M.toSimpleGraph Finset.univ) C)
    (hspan : C.length = Fintype.card V) :
    M.Supereulerian := by
  classical
  let L := C.length
  have hL3 : 3 ≤ L := hC.1
  let edge (i : Fin L) : E := (hC.2.2 i).choose
  have hedge_ends : ∀ i : Fin L,
      (M.end₁ (edge i) = C[i.1] ∧ M.end₂ (edge i) = C[(i.1 + 1) % L]'(Nat.mod_lt _ (by omega))) ∨
      (M.end₁ (edge i) = C[(i.1 + 1) % L]'(Nat.mod_lt _ (by omega)) ∧ M.end₂ (edge i) = C[i.1]) :=
    fun i => (hC.2.2 i).choose_spec.2
  have hC_inj : ∀ i j : Fin L, C[i.1] = C[j.1] → i = j := fun i j hij =>
    List.nodup_iff_injective_getElem.mp hC.2.1 hij
  have hedge_inj : Function.Injective edge := by
    intro i j hij
    have h1 := hedge_ends i
    have h2 := hij ▸ hedge_ends j
    have hkill : ∀ (a b : Fin L),
        C[a.1] = C[(b.1 + 1) % L]'(Nat.mod_lt _ (by omega)) →
        C[(a.1 + 1) % L]'(Nat.mod_lt _ (by omega)) = C[b.1] → False := by
      intro a b p q
      have h1' : a.1 = (b.1 + 1) % L := congrArg Fin.val (hC_inj a ⟨(b.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ p)
      have h2' : (a.1 + 1) % L = b.1 := congrArg Fin.val (hC_inj ⟨(a.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ b q)
      have h3 : (b.1 + 2) % L = b.1 := by
        have h3' : ((b.1 + 1) % L + 1) % L = b.1 := by rw [← h1', h2']
        rw [Nat.mod_add_mod, show b.1 + 1 + 1 = b.1 + 2 by omega] at h3'
        exact h3'
      by_cases hb : b.1 + 2 < L
      · rw [Nat.mod_eq_of_lt hb] at h3; omega
      · rw [show b.1 + 2 = (b.1 + 2 - L) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3
        omega
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact hC_inj i j (a1.symm.trans b1)
    · exact (hkill i j (a1.symm.trans b1) (a2.symm.trans b2)).elim
    · exact (hkill i j (a2.symm.trans b2) (a1.symm.trans b1)).elim
    · exact hC_inj i j (a2.symm.trans b2)
  let S : Finset E := Finset.univ.image edge
  have hcov : ∀ v : V, ∃ k : Fin L, C[k.1] = v := by
    have htoFin : C.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hC.2.1]; exact hspan
    intro v
    have hv : v ∈ C := List.mem_toFinset.mp (htoFin ▸ Finset.mem_univ v)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
    exact ⟨⟨idx, hidx⟩, rfl⟩
  have hreach0 : ∀ k : ℕ, (hk : k < L) → (M.toSimpleGraph S).Reachable (C[0]'(by omega)) (C[k]'hk) := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k' ih =>
      intro hk
      have hadj : (M.toSimpleGraph S).Adj (C[k']'(by omega)) (C[k' + 1]'hk) := by
        refine ⟨edge ⟨k', by omega⟩, Finset.mem_image_of_mem edge (Finset.mem_univ _), ?_⟩
        have hmod : (k' + 1) % L = k' + 1 := Nat.mod_eq_of_lt hk
        simpa only [hmod] using hedge_ends ⟨k', by omega⟩
      exact (ih (by omega)).trans hadj.reachable
  have : Nonempty V := ⟨C[0]'(by omega)⟩
  refine ⟨S, ⟨fun u v => ?_⟩, fun v => ?_⟩
  · obtain ⟨ku, rfl⟩ := hcov u
    obtain ⟨kv, rfl⟩ := hcov v
    exact (hreach0 ku.1 ku.2).symm.trans (hreach0 kv.1 kv.2)
  · obtain ⟨k, rfl⟩ := hcov v
    let prev : Fin L := ⟨(k.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    have hprev_ne : prev ≠ k := by
      intro h; have hv := congrArg Fin.val h; dsimp [prev] at hv
      by_cases hk0 : k.1 = 0
      · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show k.1 + L - 1 = (k.1 - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
        omega
    have hprev_nxt : (prev.1 + 1) % L = k.1 := by
      dsimp [prev]
      by_cases hk0 : k.1 = 0
      · have h1 : (0 + L - 1) % L = L - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hk0, h1, show L - 1 + 1 = L by omega, Nat.mod_self]
      · have h1 : (k.1 + L - 1) % L = k.1 - 1 := by
          rw [show k.1 + L - 1 = (k.1 - 1) + L by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt k.2]
    have hfilt : (S.filter fun e => M.end₁ e = C[k.1] ∨ M.end₂ e = C[k.1]) = {edge k, edge prev} := by
      ext e
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, rfl⟩, hinc⟩
        have hi_or : C[i.1] = C[k.1] ∨ C[(i.1 + 1) % L]'(Nat.mod_lt _ (by omega)) = C[k.1] := by
          rcases hedge_ends i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hinc with p | p
          · exact Or.inl (a1.symm.trans p)
          · exact Or.inr (a2.symm.trans p)
          · exact Or.inr (a1.symm.trans p)
          · exact Or.inl (a2.symm.trans p)
        rcases hi_or with h1 | h2
        · left; exact congrArg edge (hC_inj i k h1)
        · right
          have hi1 : (i.1 + 1) % L = k.1 :=
            congrArg Fin.val (hC_inj ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ k h2)
          have hiprev : i = prev := by
            apply Fin.ext; dsimp [prev]
            by_cases hiL : i.1 + 1 < L
            · rw [Nat.mod_eq_of_lt hiL] at hi1
              rw [← hi1, show i.1 + 1 + L - 1 = i.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
            · have hi_eq : i.1 = L - 1 := by omega
              rw [show i.1 + 1 = L by omega, Nat.mod_self] at hi1
              rw [← hi1, Nat.zero_add, Nat.mod_eq_of_lt (by omega), hi_eq]
          exact congrArg edge hiprev
      · rintro (rfl | rfl)
        · refine ⟨⟨k, rfl⟩, ?_⟩
          rcases hedge_ends k with ⟨a1, _⟩ | ⟨_, a2⟩ <;> [exact Or.inl a1; exact Or.inr a2]
        · refine ⟨⟨prev, rfl⟩, ?_⟩
          have he := hedge_ends prev
          simp only [hprev_nxt] at he
          rcases he with ⟨_, a2⟩ | ⟨a1, _⟩ <;> [exact Or.inr a2; exact Or.inl a1]
    unfold MGraph.degIn
    rw [hfilt, Finset.card_pair (fun h => hprev_ne.symm (hedge_inj h))]
    exact ⟨1, rfl⟩

/-- **Reduced Multigraph Sparsity**: if `M` has no collapsible vertex subset of size `≥ 2`, then
every vertex subset `H` with `2 ≤ H.card` spans at most `2 * H.card - 3` edges. -/
private lemma cf_reduced_edge_bound {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (hnoCol : ∀ K : Finset V, 2 ≤ K.card → ¬M.IsCollapsible K) :
    ∀ H : Finset V, 2 ≤ H.card →
      (Finset.univ.filter fun e : E => M.end₁ e ∈ H ∧ M.end₂ e ∈ H).card ≤ 2 * H.card - 3 := by
  classical
  let eCnt (H : Finset V) : ℕ := (Finset.univ.filter fun e : E => M.end₁ e ∈ H ∧ M.end₂ e ∈ H).card
  by_contra h
  push Not at h
  let Bad : Finset (Finset V) := Finset.univ.filter fun H => 2 ≤ H.card ∧ 2 * H.card - 2 ≤ eCnt H
  have hBad_ne : Bad.Nonempty := by
    obtain ⟨H, hH2, hgt⟩ := h
    have hgt' : 2 * H.card - 2 ≤ eCnt H := by dsimp only [eCnt]; omega
    exact ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH2, hgt'⟩⟩
  obtain ⟨H, hHmem, hHmin⟩ := Finset.exists_min_image Bad Finset.card hBad_ne
  obtain ⟨hH2, hHedges⟩ := (Finset.mem_filter.mp hHmem).2
  have hpart : ∀ φ : {x : V // x ∈ H} → {x : V // x ∈ H},
      2 * ((Finset.univ.image φ).card - 1) ≤ (M.induced H).crossCount φ := by
    intro φ
    set C := Finset.univ.image φ
    by_cases hC1 : C.card ≤ 1
    · omega
    let part (c : {x : V // x ∈ H}) : Finset V :=
      (Finset.univ.filter fun v : {x : V // x ∈ H} => φ v = c).map ⟨Subtype.val, Subtype.val_injective⟩
    have hpart_sub : ∀ c ∈ C, part c ⊆ H := by
      intro c _ x hx; obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx; exact v.2
    have hpart_ne : ∀ c ∈ C, (part c).Nonempty := by
      intro c hc; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨v.1, Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩, rfl⟩⟩
    have hpart_disj : (C : Set {x : V // x ∈ H}).PairwiseDisjoint part := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨v₁, hv1, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨v₂, hv2, hvEq⟩ := Finset.mem_map.mp h2
      have : v₁ = v₂ := Subtype.ext hvEq.symm
      exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (this ▸ (Finset.mem_filter.mp hv2).2))
    have hpart_union : C.biUnion part = H := by
      ext x
      simp only [Finset.mem_biUnion, part, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, _, v, _, rfl⟩; exact v.2
      · intro hx; exact ⟨φ ⟨x, hx⟩, Finset.mem_image_of_mem φ (Finset.mem_univ _), ⟨x, hx⟩, rfl, rfl⟩
    have hcard_sum : ∑ c ∈ C, (part c).card = H.card := by
      rw [← Finset.card_biUnion hpart_disj, hpart_union]
    have hpart_lt : ∀ c ∈ C, (part c).card < H.card := by
      intro c hc
      have hne_other : ∃ c' ∈ C, c' ≠ c := by
        by_contra hno; push Not at hno
        have hsub : C ⊆ {c} := fun x hx => Finset.mem_singleton.mpr (hno x hx)
        have := Finset.card_le_card hsub; simp at this; omega
      obtain ⟨c', hc', hne'⟩ := hne_other
      have h1 : 1 ≤ (part c').card := Finset.card_pos.mpr (hpart_ne c' hc')
      have hle : (part c).card + (part c').card ≤ ∑ x ∈ C, (part x).card := by
        have hpair : ({c, c'} : Finset _) ⊆ C := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hc
          · rw [Finset.mem_singleton.mp hx']; exact hc'
        have := Finset.sum_le_sum_of_subset (f := fun x => (part x).card) hpair
        rw [Finset.sum_pair hne'.symm] at this; exact this
      omega
    have hpart_edge_le : ∀ c ∈ C, eCnt (part c) ≤ 2 * (part c).card - 2 := by
      intro c hc
      by_cases h1 : (part c).card ≤ 1
      · have hzero : eCnt (part c) = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e _ ⟨he1, he2⟩
          exact M.ne e (Finset.card_le_one.mp h1 _ he1 _ he2)
        have hpos := Finset.card_pos.mpr (hpart_ne c hc)
        omega
      · have hnotBad : part c ∉ Bad := fun hm => by
          have := hHmin (part c) hm; have := hpart_lt c hc; omega
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnotBad
        have := hnotBad (by omega)
        omega
    -- Partition the edges inside `H` into crossing edges and edges internal to each `part c`!
    let EH : Finset E := Finset.univ.filter fun e => M.end₁ e ∈ H ∧ M.end₂ e ∈ H
    let ECross : Finset E := EH.filter fun e =>
      ∃ (h1 : M.end₁ e ∈ H) (h2 : M.end₂ e ∈ H), φ ⟨M.end₁ e, h1⟩ ≠ φ ⟨M.end₂ e, h2⟩
    let EIn (c : {x : V // x ∈ H}) : Finset E := Finset.univ.filter fun e => M.end₁ e ∈ part c ∧ M.end₂ e ∈ part c
    have hcross_eq : (M.induced H).crossCount φ = ECross.card := by
      unfold MGraph.crossCount
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        have hne := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, e.2.1, e.2.2, hne⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro e he
        obtain ⟨heH, h1, h2, hne⟩ := Finset.mem_filter.mp he
        exact ⟨⟨e, h1, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
    have hEIn_disj : (C : Set {x : V // x ∈ H}).PairwiseDisjoint EIn := by
      intro c₁ hc₁ c₂ hc₂ hne
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      exact Finset.disjoint_left.mp (hpart_disj hc₁ hc₂ hne)
        (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hdisj_ci : Disjoint ECross (C.biUnion EIn) := by
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      obtain ⟨_, he1, he2, hne⟩ := Finset.mem_filter.mp h1
      obtain ⟨c, _, heIn⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨p1, p2⟩ := (Finset.mem_filter.mp heIn).2
      obtain ⟨v₁, hv1, hv1eq⟩ := Finset.mem_map.mp p1
      obtain ⟨v₂, hv2, hv2eq⟩ := Finset.mem_map.mp p2
      have ev1 : v₁ = ⟨M.end₁ e, he1⟩ := Subtype.ext hv1eq
      have ev2 : v₂ = ⟨M.end₂ e, he2⟩ := Subtype.ext hv2eq
      exact hne ((ev1 ▸ (Finset.mem_filter.mp hv1).2).trans (ev2 ▸ (Finset.mem_filter.mp hv2).2).symm)
    have hEH_eq : EH = ECross ∪ C.biUnion EIn := by
      ext e
      simp only [EH, ECross, EIn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_biUnion]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hne : φ ⟨M.end₁ e, h1⟩ ≠ φ ⟨M.end₂ e, h2⟩
        · exact Or.inl ⟨⟨h1, h2⟩, h1, h2, hne⟩
        · push Not at hne
          refine Or.inr ⟨φ ⟨M.end₁ e, h1⟩, Finset.mem_image_of_mem φ (Finset.mem_univ _), ?_, ?_⟩
          · exact Finset.mem_map.mpr ⟨⟨M.end₁ e, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          · exact Finset.mem_map.mpr ⟨⟨M.end₂ e, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩, rfl⟩
      · rintro (⟨h, _⟩ | ⟨c, hc, h1, h2⟩)
        · exact h
        · exact ⟨hpart_sub c hc h1, hpart_sub c hc h2⟩
    have hEH_card : eCnt H = (M.induced H).crossCount φ + ∑ c ∈ C, eCnt (part c) := by
      change EH.card = _
      rw [hEH_eq, Finset.card_union_of_disjoint hdisj_ci, hcross_eq, Finset.card_biUnion hEIn_disj]
    have hsum_bound : (∑ c ∈ C, eCnt (part c)) + 2 * C.card ≤ 2 * H.card := by
      calc (∑ c ∈ C, eCnt (part c)) + 2 * C.card
          = ∑ c ∈ C, (eCnt (part c) + 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ c ∈ C, (2 * (part c).card) := by
              refine Finset.sum_le_sum fun c hc => ?_
              have hle := hpart_edge_le c hc
              have hpos := Finset.card_pos.mpr (hpart_ne c hc)
              omega
        _ = 2 * H.card := by rw [← Finset.mul_sum, hcard_sum]
    omega
  have : Nonempty {x : V // x ∈ H} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    exact ⟨⟨v, hv⟩⟩
  obtain ⟨T₁, T₂, hF₁, hC₁, hF₂, hC₂, hdisj⟩ := cf_exists_two_spanningTrees (M.induced H) hpart
  exact hnoCol H hH2 (cf_collapsible_of_two_spanningTrees (M.induced H) hF₁ hC₁ hF₂ hC₂ hdisj)

/-- Consequences of being reduced (`no collapsible K` with `2 ≤ K.card`) and 3-edge-connected
with `2 ≤ |V|`: simple, triangle-free, `δ ≥ 3`, and degree-sum sparsity `≤ 4|H| - 6`. -/
private lemma cf_reduced_props {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) [DecidableRel (M.toSimpleGraph Finset.univ).Adj]
    (hcard2 : 2 ≤ Fintype.card V) (h3 : M.Is3EdgeConn)
    (hnoCol : ∀ K : Finset V, 2 ≤ K.card → ¬M.IsCollapsible K) :
    let G := M.toSimpleGraph Finset.univ
    (∀ e₁ e₂ : E, M.sameEnds e₁ e₂ → e₁ = e₂) ∧
    (∀ u v w : V, ¬(G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)) ∧
    (∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card) ∧
    (∀ H : Finset V, 2 ≤ H.card →
      ∑ v ∈ H, (H.filter (G.Adj v)).card ≤ 4 * H.card - 6) := by
  dsimp only
  let G := M.toSimpleGraph Finset.univ
  have hbound := cf_reduced_edge_bound M hnoCol
  have hsimple : ∀ e₁ e₂ : E, M.sameEnds e₁ e₂ → e₁ = e₂ := by
    intro e₁ e₂ hse
    let H : Finset V := {M.end₁ e₁, M.end₂ e₁}
    have hH2 : H.card = 2 := Finset.card_pair (M.ne e₁)
    have hle := hbound H (by omega)
    rw [hH2] at hle
    have h1 : e₁ ∈ Finset.univ.filter fun e : E => M.end₁ e ∈ H ∧ M.end₂ e ∈ H := by
      simp [H]
    have h2 : e₂ ∈ Finset.univ.filter fun e : E => M.end₁ e ∈ H ∧ M.end₂ e ∈ H := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, Finset.mem_insert, Finset.mem_singleton]
      rcases hse with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q]
    exact Finset.card_le_one.mp (by omega) _ h1 _ h2
  have htri : ∀ u v w : V, ¬(G.Adj u v ∧ G.Adj v w ∧ G.Adj w u) := by
    intro u v w ⟨⟨e12, _, h12⟩, ⟨e23, _, h23⟩, ⟨e31, _, h31⟩⟩
    have huv : u ≠ v := by rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact M.ne e12; exact (M.ne e12).symm
    have hvw : v ≠ w := by rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact M.ne e23; exact (M.ne e23).symm
    have hwu : w ≠ u := by rcases h31 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact M.ne e31; exact (M.ne e31).symm
    let K : Finset V := {u, v, w}
    have hK3 : K.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hvw]
    exact hnoCol K (by omega) (cf_collapsible_of_triangle M huv hwu.symm hvw e12 e23 e31 h12 h23 h31)
  -- For any `H : Finset V` and `v ∈ H`, `(H.filter (G.Adj v)).card` equals incident edges in `E_H`!
  have hdeg_in_H : ∀ (H : Finset V) (v : V), v ∈ H →
      (H.filter (G.Adj v)).card =
      ((Finset.univ.filter fun e : E => M.end₁ e ∈ H ∧ M.end₂ e ∈ H).filter
        fun e : E => M.end₁ e = v ∨ M.end₂ e = v).card := by
    intro H v hvH
    let pickE : ∀ w : V, w ∈ H.filter (G.Adj v) → E := fun w hw => (Finset.mem_filter.mp hw).2.choose
    refine Finset.card_bij pickE ?_ ?_ ?_
    · intro w hw
      have hspec := (Finset.mem_filter.mp hw).2.choose_spec.2
      have hwH := (Finset.mem_filter.mp hw).1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hspec with ⟨p, q⟩ | ⟨p, q⟩
      · exact ⟨⟨p.symm ▸ hvH, q.symm ▸ hwH⟩, Or.inl p⟩
      · exact ⟨⟨p.symm ▸ hwH, q.symm ▸ hvH⟩, Or.inr q⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : (M.end₁ (pickE w₁ hw₁) = v ∧ M.end₂ (pickE w₁ hw₁) = w₁) ∨
          (M.end₁ (pickE w₁ hw₁) = w₁ ∧ M.end₂ (pickE w₁ hw₁) = v) :=
        (Finset.mem_filter.mp hw₁).2.choose_spec.2
      have h2 : (M.end₁ (pickE w₂ hw₂) = v ∧ M.end₂ (pickE w₂ hw₂) = w₂) ∨
          (M.end₁ (pickE w₂ hw₂) = w₂ ∧ M.end₂ (pickE w₂ hw₂) = v) :=
        (Finset.mem_filter.mp hw₂).2.choose_spec.2
      rw [← heq] at h2
      rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact a2.symm.trans b2
      · exact (M.ne _ (a1.trans b2.symm)).elim
      · exact (M.ne _ (b1.trans a2.symm)).elim
      · exact a1.symm.trans b1
    · intro e he
      obtain ⟨heH, hinc⟩ := Finset.mem_filter.mp he
      obtain ⟨h1H, h2H⟩ := (Finset.mem_filter.mp heH).2
      let w := if M.end₁ e = v then M.end₂ e else M.end₁ e
      have hw_mem : w ∈ H.filter (G.Adj v) := by
        refine Finset.mem_filter.mpr ⟨?_, e, Finset.mem_univ _, ?_⟩
        · dsimp only [w]; split_ifs <;> assumption
        · rcases hinc with p | p
          · have hw_eq : w = M.end₂ e := by simp [w, p]
            rw [hw_eq]; exact Or.inl ⟨p, rfl⟩
          · have hne : M.end₁ e ≠ v := fun h => M.ne e (h.trans p.symm)
            have hw_eq : w = M.end₁ e := by simp [w, hne]
            rw [hw_eq]; exact Or.inr ⟨rfl, p⟩
      refine ⟨w, hw_mem, hsimple (pickE w hw_mem) e ?_⟩
      have hch : (M.end₁ (pickE w hw_mem) = v ∧ M.end₂ (pickE w hw_mem) = w) ∨
          (M.end₁ (pickE w hw_mem) = w ∧ M.end₂ (pickE w hw_mem) = v) :=
        (Finset.mem_filter.mp hw_mem).2.choose_spec.2
      rcases hinc with p | p
      · have hw_eq : w = M.end₂ e := by simp [w, p]
        rcases hch with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact Or.inl ⟨a1.trans p.symm, a2.trans hw_eq⟩
        · exact Or.inr ⟨a1.trans hw_eq, a2.trans p.symm⟩
      · have hne : M.end₁ e ≠ v := fun h => M.ne e (h.trans p.symm)
        have hw_eq : w = M.end₁ e := by simp [w, hne]
        rcases hch with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact Or.inr ⟨a1.trans p.symm, a2.trans hw_eq⟩
        · exact Or.inl ⟨a1.trans hw_eq, a2.trans p.symm⟩
  have hmin3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card := by
    intro v
    rw [hdeg_in_H Finset.univ v (Finset.mem_univ v)]
    have hsing_ne : ({v} : Finset V) ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; simp at this; omega
    have hcut := h3 {v} (Finset.singleton_nonempty v) hsing_ne
    have hEq : M.cutSize {v} =
        ((Finset.univ.filter fun e : E => M.end₁ e ∈ (Finset.univ : Finset V) ∧ M.end₂ e ∈ (Finset.univ : Finset V)).filter
          fun e : E => M.end₁ e = v ∨ M.end₂ e = v).card := by
      unfold MGraph.cutSize; congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self, Finset.mem_singleton]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact Or.inl h1; exact Or.inr h2]
      · rintro (h1 | h2)
        · exact Or.inl ⟨h1, fun h => M.ne e (h1.trans h.symm)⟩
        · exact Or.inr ⟨fun h => M.ne e (h.trans h2.symm), h2⟩
    omega
  have hdegSum_le : ∀ H : Finset V, 2 ≤ H.card →
      ∑ v ∈ H, (H.filter (G.Adj v)).card ≤ 4 * H.card - 6 := by
    intro H hH2
    let EH : Finset E := Finset.univ.filter fun e : E => M.end₁ e ∈ H ∧ M.end₂ e ∈ H
    have hdouble : ∑ v ∈ H, (H.filter (G.Adj v)).card = 2 * EH.card := by
      calc ∑ v ∈ H, (H.filter (G.Adj v)).card
          = ∑ v ∈ H, (EH.filter fun e : E => M.end₁ e = v ∨ M.end₂ e = v).card :=
              Finset.sum_congr rfl fun v hv => hdeg_in_H H v hv
        _ = ∑ v ∈ H, ∑ e ∈ EH, if M.end₁ e = v ∨ M.end₂ e = v then 1 else 0 :=
              Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
        _ = ∑ e ∈ EH, ∑ v ∈ H, if M.end₁ e = v ∨ M.end₂ e = v then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ EH, 2 := by
              refine Finset.sum_congr rfl fun e he => ?_
              obtain ⟨h1H, h2H⟩ := (Finset.mem_filter.mp he).2
              rw [← Finset.card_filter]
              have hpair : (H.filter fun v => M.end₁ e = v ∨ M.end₂ e = v) = {M.end₁ e, M.end₂ e} := by
                ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨_, p | p⟩ <;> [exact Or.inl p.symm; exact Or.inr p.symm]
                · rintro (rfl | rfl) <;> [exact ⟨h1H, Or.inl rfl⟩; exact ⟨h2H, Or.inr rfl⟩]
              rw [hpair, Finset.card_pair (M.ne e)]
        _ = 2 * EH.card := by simp [Nat.mul_comm]
    have hle : EH.card ≤ 2 * H.card - 3 := hbound H hH2
    omega
  exact ⟨hsimple, htri, hmin3, hdegSum_le⟩

/-! #### Lemma 5.1 (Cycle `≥ 6`) and Lemma 5.2 (2-Connectedness) -/

/-- **Lemma 5.1**: Every nonempty finite triangle-free simple graph with minimum degree `≥ 3`
contains a simple cycle of length at least `6`. -/
private lemma cf_exists_cycle_ge_six {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : ∀ u v w : V, ¬(G.Adj u v ∧ G.Adj v w ∧ G.Adj w u))
    (hmin3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card) :
    ∃ C : List V, IsSimpleCycle G C ∧ 6 ≤ C.length := by
  classical
  let Good (n : ℕ) : Prop := ∃ P : List V, P.length = n ∧ P.Nodup ∧ P.IsChain G.Adj
  have h1 : Good 1 := ⟨[Classical.arbitrary V], rfl, List.nodup_singleton _, List.isChain_singleton _⟩
  have hbound : ∀ n, Good n → n ≤ Fintype.card V := by
    rintro n ⟨P, rfl, hnd, _⟩
    calc P.length = P.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  let NSet : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter Good
  have hNne : NSet.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound 1 h1; omega), h1⟩⟩
  obtain ⟨nmax, hnmax_mem, hnmax⟩ := Finset.exists_max_image NSet id hNne
  obtain ⟨_, P, hPlen, hPnd, hPch⟩ := Finset.mem_filter.mp hnmax_mem
  have h1le : 1 ≤ nmax := hnmax 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound 1 h1; omega), h1⟩)
  have hPpos : 0 < P.length := by omega
  let x : V := P[0]'hPpos
  -- Every neighbor of `x` lies in `P` (else prepend to contradict maximality of `nmax`)!
  have hnbr_in : ∀ y : V, G.Adj x y → y ∈ P := by
    intro y hxy
    by_contra hyP
    have hnd' : (y :: P).Nodup := List.nodup_cons.mpr ⟨hyP, hPnd⟩
    have hch' : (y :: P).IsChain G.Adj := by
      cases hPeq : P with
      | nil => simp [hPeq] at hPpos
      | cons p0 pt =>
        have hp0 : p0 = x := by simp [x, hPeq]
        exact List.isChain_cons_cons.mpr ⟨hp0.symm ▸ hxy.symm, hPeq ▸ hPch⟩
    have hgood : Good (nmax + 1) := ⟨y :: P, by simp [hPlen], hnd', hch'⟩
    have hle := hnmax (nmax + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hbound (nmax + 1) hgood; omega), hgood⟩)
    dsimp at hle; omega
  let Idx : Finset ℕ := (Finset.range P.length).filter fun i => ∃ hi : i < P.length, G.Adj x (P[i]'hi)
  have hIdx_card : Idx.card = (Finset.univ.filter (G.Adj x)).card := by
    refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hadj⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    · intro i hi j hj heq
      have h1 := (List.nodup_iff_injective_getElem.mp hPnd)
        (a₁ := ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
        (a₂ := ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩) heq
      exact congrArg Fin.val h1
    · intro y hy
      have hxy : G.Adj x y := (Finset.mem_filter.mp hy).2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hnbr_in y hxy)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hxy⟩, rfl⟩
  have hIdx3 : 3 ≤ Idx.card := by rw [hIdx_card]; exact hmin3 x
  have h0not : 0 ∉ Idx := by
    intro h0; obtain ⟨_, hadj⟩ := (Finset.mem_filter.mp h0).2
    exact G.loopless.irrefl x hadj
  have h2not : 2 ∉ Idx := by
    intro h2; obtain ⟨h2lt, h02⟩ := (Finset.mem_filter.mp h2).2
    have h01 : G.Adj x (P[1]'(by omega)) := List.isChain_iff_getElem.mp hPch 0 (by omega)
    have h12 : G.Adj (P[1]'(by omega)) (P[2]'h2lt) := List.isChain_iff_getElem.mp hPch 1 h2lt
    exact htri x (P[1]'(by omega)) (P[2]'h2lt) ⟨h01, h12, h02.symm⟩
  have h2_rem : 2 ≤ (Idx.erase 1).card := by
    have := Finset.card_erase_le (a := 1) (s := Idx)
    by_cases h1in : 1 ∈ Idx
    · rw [Finset.card_erase_of_mem h1in]; omega
    · rw [Finset.erase_eq_of_notMem h1in]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Idx.erase 1).card)
  -- Ensure `a < b` by swapping if needed!
  have hex_ab : ∃ a' b' : ℕ, a' ∈ Idx.erase 1 ∧ b' ∈ Idx.erase 1 ∧ a' < b' := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, ha, hb, hlt⟩
    · exact ⟨b, a, hb, ha, hgt⟩
  obtain ⟨i, j, hi_er, hj_er, hij⟩ := hex_ab
  have hiIdx : i ∈ Idx := Finset.mem_of_mem_erase hi_er
  have hjIdx : j ∈ Idx := Finset.mem_of_mem_erase hj_er
  have hi_ge3 : 3 ≤ i := by
    have hne1 : i ≠ 1 := (Finset.mem_erase.mp hi_er).1
    have hne0 : i ≠ 0 := fun h => h0not (h ▸ hiIdx)
    have hne2 : i ≠ 2 := fun h => h2not (h ▸ hiIdx)
    omega
  obtain ⟨hilt, hxi⟩ := (Finset.mem_filter.mp hiIdx).2
  obtain ⟨hjlt, hxj⟩ := (Finset.mem_filter.mp hjIdx).2
  have hj_ne_succ : j ≠ i + 1 := by
    intro hEq; subst hEq
    have hij_adj : G.Adj (P[i]'hilt) (P[i + 1]'hjlt) := List.isChain_iff_getElem.mp hPch i hjlt
    exact htri x (P[i]'hilt) (P[i + 1]'hjlt) ⟨hxi, hij_adj, hxj.symm⟩
  have hj_ge5 : 5 ≤ j := by omega
  let C : List V := P.take (j + 1)
  have hClen : C.length = j + 1 := by simp [C]; omega
  have hCne : C ≠ [] := fun h => by simp [h] at hClen
  have hCnd : C.Nodup := hPnd.sublist (List.take_sublist _ _)
  have hCch : C.IsChain G.Adj := hPch.prefix (List.take_prefix _ _)
  have hCclose : G.Adj (C.getLast hCne) (C.head hCne) := by
    rw [List.getLast_eq_getElem hCne, List.head_eq_getElem_zero hCne]
    simp only [hClen, C, List.getElem_take, Nat.add_sub_cancel]
    exact hxj.symm
  exact ⟨C, cf_isSimpleCycle_of_chain (by omega) hCnd hCch hCclose, by omega⟩

/-- **Lemma 5.2**: Every reduced 3-edge-connected `P₁₀`-free multigraph `M` (`2 ≤ |V|`) has a
2-connected underlying simple graph `G`. -/
private lemma cf_two_connected_of_3edgeConn_no_P10 {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (hcard2 : 2 ≤ Fintype.card V) (h3 : M.Is3EdgeConn)
    (hnoP10 : M.NoSimplePath 10)
    (hnoCol : ∀ K : Finset V, 2 ≤ K.card → ¬M.IsCollapsible K) :
    ∀ c : V, ((M.toSimpleGraph Finset.univ).induce ({c}ᶜ : Set V)).Connected := by
  classical
  set G := M.toSimpleGraph Finset.univ
  obtain ⟨hsimple, htri, hmin3, _⟩ := cf_reduced_props M hcard2 h3 hnoCol
  intro c
  by_contra hnotConn
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty ({c}ᶜ : Set V) := by
    obtain ⟨v, hv⟩ := exists_ne c
    exact ⟨⟨v, hv⟩⟩
  have hex_pair : ∃ u₀ v₀ : {x : V // x ≠ c}, ¬(G.induce ({c}ᶜ : Set V)).Reachable u₀ v₀ := by
    by_contra h
    push Not at h
    exact hnotConn ⟨h⟩
  obtain ⟨u₀, v₀, hnotReach⟩ := hex_pair
  -- Define the two disjoint components `C₁, C₂` of `u₀, v₀` in `G - {c}`!
  let compOf (s : {x : V // x ≠ c}) : Finset V :=
    Finset.univ.filter fun x => ∃ hx : x ≠ c, (G.induce ({c}ᶜ : Set V)).Reachable s ⟨x, hx⟩
  -- For any component `K := compOf s`, construct a simple path `P` of length `≥ 6` inside `insert c K` starting at `c`!
  have hpath_from_comp : ∀ (s : {x : V // x ≠ c}),
      ∃ P : List V, 6 ≤ P.length ∧ P.Nodup ∧ P.IsChain G.Adj ∧
        (∀ x ∈ P, x ∈ insert c (compOf s)) ∧
        (∀ hP : P ≠ [], P.head hP = c) := by
    intro s
    let K : Finset V := compOf s
    have hsK : s.1 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, SimpleGraph.Reachable.refl _⟩
    have hcnotK : c ∉ K := by simp [K, compOf]
    have hKclosed : ∀ x ∈ K, ∀ y : V, G.Adj x y → y ∈ insert c K := by
      intro x hx y hxy
      by_cases hyc : y = c
      · exact Finset.mem_insert.mpr (Or.inl hyc)
      · obtain ⟨hxne, hreach⟩ := (Finset.mem_filter.mp hx).2
        have hadj : (G.induce ({c}ᶜ : Set V)).Adj ⟨x, hxne⟩ ⟨y, hyc⟩ := hxy
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, hreach.trans hadj.reachable⟩)
    let B : Finset V := insert c K
    let GB := G.induce (B : Set V)
    have hGB_tri : ∀ a b d : {x : V // x ∈ B}, ¬(GB.Adj a b ∧ GB.Adj b d ∧ GB.Adj d a) :=
      fun a b d h => htri a.1 b.1 d.1 h
    have hGB_min3 : ∀ a : {x : V // x ∈ B}, 3 ≤ (Finset.univ.filter (GB.Adj a)).card := by
      intro a
      by_cases hac : a.1 = c
      · -- `deg_{GB}(c) = M.cutSize K ≥ 3`!
        have hcut3 : 3 ≤ M.cutSize K :=
          h3 K ⟨s.1, hsK⟩ (fun h => hcnotK (h ▸ Finset.mem_univ c))
        have hdeg_eq : (Finset.univ.filter (GB.Adj a)).card = M.cutSize K := by
          unfold MGraph.cutSize
          let pickE : ∀ b : {x : V // x ∈ B}, b ∈ Finset.univ.filter (GB.Adj a) → E :=
            fun b hb => (Finset.mem_filter.mp hb).2.choose
          refine Finset.card_bij pickE ?_ ?_ ?_
          · intro b hb
            have hspec : (M.end₁ (pickE b hb) = a.1 ∧ M.end₂ (pickE b hb) = b.1) ∨
                (M.end₁ (pickE b hb) = b.1 ∧ M.end₂ (pickE b hb) = a.1) :=
              (Finset.mem_filter.mp hb).2.choose_spec.2
            have hbK : b.1 ∈ K := by
              rcases Finset.mem_insert.mp b.2 with hbc | hbK
              · have hcc : G.Adj a.1 b.1 := (Finset.mem_filter.mp hb).2
                rw [hac, hbc] at hcc
                exact (G.loopless.irrefl c hcc).elim
              · exact hbK
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hspec with ⟨p, q⟩ | ⟨p, q⟩
            · exact Or.inr ⟨by rw [p, hac]; exact hcnotK, by rw [q]; exact hbK⟩
            · exact Or.inl ⟨by rw [p]; exact hbK, by rw [q, hac]; exact hcnotK⟩
          · intro b₁ hb₁ b₂ hb₂ heq
            have h1 : (M.end₁ (pickE b₁ hb₁) = a.1 ∧ M.end₂ (pickE b₁ hb₁) = b₁.1) ∨
                (M.end₁ (pickE b₁ hb₁) = b₁.1 ∧ M.end₂ (pickE b₁ hb₁) = a.1) :=
              (Finset.mem_filter.mp hb₁).2.choose_spec.2
            have h2 : (M.end₁ (pickE b₂ hb₂) = a.1 ∧ M.end₂ (pickE b₂ hb₂) = b₂.1) ∨
                (M.end₁ (pickE b₂ hb₂) = b₂.1 ∧ M.end₂ (pickE b₂ hb₂) = a.1) :=
              (Finset.mem_filter.mp hb₂).2.choose_spec.2
            rw [← heq] at h2
            apply Subtype.ext
            rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
            · exact a2.symm.trans b2
            · exact (M.ne _ (a1.trans b2.symm)).elim
            · exact (M.ne _ (b1.trans a2.symm)).elim
            · exact a1.symm.trans b1
          · intro e he
            have hcr := (Finset.mem_filter.mp he).2
            have hc_inc : (M.end₁ e = c ∧ M.end₂ e ∈ K) ∨ (M.end₂ e = c ∧ M.end₁ e ∈ K) := by
              rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have h12 : G.Adj (M.end₁ e) (M.end₂ e) := ⟨e, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
                rcases Finset.mem_insert.mp (hKclosed _ h1 _ h12) with p | p
                · exact Or.inr ⟨p, h1⟩
                · exact (h2 p).elim
              · have h21 : G.Adj (M.end₂ e) (M.end₁ e) := ⟨e, Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
                rcases Finset.mem_insert.mp (hKclosed _ h2 _ h21) with p | p
                · exact Or.inl ⟨p, h2⟩
                · exact (h1 p).elim
            let y : V := if M.end₁ e = c then M.end₂ e else M.end₁ e
            have hyB : y ∈ B := by
              dsimp only [y]
              rcases hc_inc with ⟨p, q⟩ | ⟨p, q⟩
              · simp only [p, ↓reduceIte]; exact Finset.mem_insert_of_mem q
              · have hne : M.end₁ e ≠ c := fun h => M.ne e (h.trans p.symm)
                simp only [hne, ↓reduceIte]; exact Finset.mem_insert_of_mem q
            have hadj_ay : GB.Adj a ⟨y, hyB⟩ := by
              refine ⟨e, Finset.mem_univ _, ?_⟩
              change (M.end₁ e = a.1 ∧ M.end₂ e = y) ∨ (M.end₁ e = y ∧ M.end₂ e = a.1)
              rw [hac]
              rcases hc_inc with ⟨p, _⟩ | ⟨p, _⟩
              · have hy_eq : y = M.end₂ e := by simp [y, p]
                rw [hy_eq]; exact Or.inl ⟨p, rfl⟩
              · have hne : M.end₁ e ≠ c := fun h => M.ne e (h.trans p.symm)
                have hy_eq : y = M.end₁ e := by simp [y, hne]
                rw [hy_eq]; exact Or.inr ⟨rfl, p⟩
            have hy_mem : (⟨y, hyB⟩ : {x : V // x ∈ B}) ∈ Finset.univ.filter (GB.Adj a) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_ay⟩
            refine ⟨⟨y, hyB⟩, hy_mem, hsimple (pickE ⟨y, hyB⟩ hy_mem) e ?_⟩
            have hch : (M.end₁ (pickE ⟨y, hyB⟩ hy_mem) = c ∧ M.end₂ (pickE ⟨y, hyB⟩ hy_mem) = y) ∨
                (M.end₁ (pickE ⟨y, hyB⟩ hy_mem) = y ∧ M.end₂ (pickE ⟨y, hyB⟩ hy_mem) = c) := by
              have h0 : (M.end₁ (pickE ⟨y, hyB⟩ hy_mem) = a.1 ∧ M.end₂ (pickE ⟨y, hyB⟩ hy_mem) = y) ∨
                  (M.end₁ (pickE ⟨y, hyB⟩ hy_mem) = y ∧ M.end₂ (pickE ⟨y, hyB⟩ hy_mem) = a.1) :=
                (Finset.mem_filter.mp hy_mem).2.choose_spec.2
              rcases h0 with ⟨a1, a2⟩ | ⟨a1, a2⟩
              · exact Or.inl ⟨a1.trans hac, a2⟩
              · exact Or.inr ⟨a1, a2.trans hac⟩
            rcases hc_inc with ⟨p, _⟩ | ⟨p, _⟩
            · have hy_eq : y = M.end₂ e := by simp [y, p]
              rcases hch with ⟨a1, a2⟩ | ⟨a1, a2⟩
              · exact Or.inl ⟨a1.trans p.symm, a2.trans hy_eq⟩
              · exact Or.inr ⟨a1.trans hy_eq, a2.trans p.symm⟩
            · have hne : M.end₁ e ≠ c := fun h => M.ne e (h.trans p.symm)
              have hy_eq : y = M.end₁ e := by simp [y, hne]
              rcases hch with ⟨a1, a2⟩ | ⟨a1, a2⟩
              · exact Or.inr ⟨a1.trans p.symm, a2.trans hy_eq⟩
              · exact Or.inl ⟨a1.trans hy_eq, a2.trans p.symm⟩
        omega
      · -- `a.1 ∈ K`, so every `G`-neighbor of `a.1` lies in `B`!
        have haK : a.1 ∈ K := by
          rcases Finset.mem_insert.mp a.2 with p | p
          · exact (hac p).elim
          · exact p
        have hdeg_eq : (Finset.univ.filter (GB.Adj a)).card = (Finset.univ.filter (G.Adj a.1)).card := by
          refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
          · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro y hy
            have hadj : G.Adj a.1 y := (Finset.mem_filter.mp hy).2
            exact ⟨⟨y, hKclosed a.1 haK y hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
        rw [hdeg_eq]; exact hmin3 a.1
    have : Nonempty {x : V // x ∈ B} := ⟨⟨c, Finset.mem_insert_self c K⟩⟩
    obtain ⟨Z, hZcyc, hZlen⟩ := cf_exists_cycle_ge_six GB hGB_tri hGB_min3
    -- `GB` is connected because `K` is connected and `c` has `≥ 3` neighbors in `K`!
    have hGB_conn : GB.Connected := by
      let cB : {x : V // x ∈ B} := ⟨c, Finset.mem_insert_self c K⟩
      obtain ⟨nbr, hnbr⟩ := Finset.card_pos.mp (by have := hGB_min3 cB; omega : 0 < (Finset.univ.filter (GB.Adj cB)).card)
      have hcnbr : GB.Adj cB nbr := (Finset.mem_filter.mp hnbr).2
      have hnbrK : nbr.1 ∈ K := by
        rcases Finset.mem_insert.mp nbr.2 with p | p
        · have hnc : nbr = cB := Subtype.ext p
          exact (GB.loopless.irrefl cB (hnc ▸ hcnbr)).elim
        · exact p
      have hreach_K : ∀ a : {x : V // x ∈ B}, a.1 ∈ K → GB.Reachable ⟨s.1, Finset.mem_insert_of_mem hsK⟩ a := by
        intro a haK
        obtain ⟨hane, hr⟩ := (Finset.mem_filter.mp haK).2
        obtain ⟨w⟩ := hr
        have hlift : ∀ {p q : ({c}ᶜ : Set V)} (walk : (G.induce ({c}ᶜ : Set V)).Walk p q),
            (hp : p.1 ∈ B) → (hq : q.1 ∈ B) → (∀ z ∈ walk.support, z.1 ∈ K) →
            GB.Reachable ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
          intro p q walk
          induction walk with
          | nil => intro hp hq _; exact SimpleGraph.Reachable.refl _
          | @cons p r q hadj rest ih =>
            intro hp hq hsupp
            have hrB : r.1 ∈ B := Finset.mem_insert_of_mem
              (hsupp r (by rw [Walk.support_cons]; exact List.mem_cons_of_mem p (Walk.start_mem_support rest)))
            have hadjB : GB.Adj ⟨p.1, hp⟩ ⟨r.1, hrB⟩ := hadj
            exact hadjB.reachable.trans
              (ih hrB hq fun z hz => hsupp z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem p hz))
        refine hlift w (Finset.mem_insert_of_mem hsK) a.2 fun z hz => ?_
        have hsz : (G.induce ({c}ᶜ : Set V)).Reachable s z := ⟨w.takeUntil z hz⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, hsz⟩
      have hreach_c : ∀ a : {x : V // x ∈ B}, GB.Reachable cB a := by
        intro a
        by_cases hac : a = cB
        · rw [hac]
        · have haK : a.1 ∈ K := by
            rcases Finset.mem_insert.mp a.2 with p | p
            · exact (hac (Subtype.ext p)).elim
            · exact p
          exact hcnbr.reachable.trans ((hreach_K nbr hnbrK).symm.trans (hreach_K a haK))
      exact ⟨fun a b => (hreach_c a).symm.trans (hreach_c b)⟩
    let cB : {x : V // x ∈ B} := ⟨c, Finset.mem_insert_self c K⟩
    by_cases hcZ : cB ∈ Z
    · obtain ⟨k, hk, hZk⟩ := List.getElem_of_mem hcZ
      let Z' := Z.drop k ++ Z.take k
      have hZ'cyc := cf_cycle_rotate hZcyc k hk
      have hZ'len : Z'.length = Z.length := by
        simp only [Z', List.length_append, List.length_drop, List.length_take]; omega
      let P : List V := Z'.map Subtype.val
      refine ⟨P, by simp [P, hZ'len]; omega, hZ'cyc.2.1.map Subtype.val_injective, ?_, ?_, ?_⟩
      · rw [List.isChain_iff_getElem]
        intro i hi
        simp only [P, List.length_map] at hi
        simp only [P, List.getElem_map]
        exact List.isChain_iff_getElem.mp (cf_cycle_isChain hZ'cyc) i hi
      · intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact a.2
      · intro hP
        have hZ'ne : Z' ≠ [] := fun h => hP (by simp [P, h])
        simp only [P, List.head_map, List.head_eq_getElem_zero hZ'ne]
        have hget0 : Z'[0]'(List.length_pos_of_ne_nil hZ'ne) = Z[k]'hk := by
          dsimp only [Z']; rw [List.getElem_append_left (by simp; omega)]; simp
        rw [hget0, hZk]
    · -- `cB ∉ Z`: connect `cB` to `Z` via a shortest path `W` in `GB`!
      have hZne : Z ≠ [] := fun h => by simp [h] at hZlen
      obtain ⟨w0⟩ := hGB_conn cB (Z.head hZne)
      obtain ⟨W, hWne, hWnd, hWch, hWhead, hWlast, _, hWnoZ, _⟩ :=
        cf_exists_min_chain GB.Adj (fun x => x = cB) (fun x => x ∈ Z)
          ⟨w0.support, w0.support_ne_nil, by
            have hwc : ∀ {a b : {x : V // x ∈ B}} (q : GB.Walk a b), q.support.IsChain GB.Adj := by
              intro a b q; induction q with
              | nil => simp
              | cons h r ih =>
                rw [Walk.support_cons]; cases r with
                | nil => exact List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩
                | cons h' r' => exact List.isChain_cons_cons.mpr ⟨h, ih⟩
            exact hwc w0, by simp, by simp [List.head_mem hZne]⟩
      obtain ⟨k, hk, hZk⟩ := List.getElem_of_mem hWlast
      let Z' := Z.drop k ++ Z.take k
      have hZ'cyc := cf_cycle_rotate hZcyc k hk
      have hZ'len : Z'.length = Z.length := by
        simp only [Z', List.length_append, List.length_drop, List.length_take]; omega
      have hZ'ne : Z' ≠ [] := fun h => by simp [h] at hZ'len; omega
      have hZ'head : Z'.head hZ'ne = W.getLast hWne := by
        rw [List.head_eq_getElem_zero hZ'ne]
        dsimp only [Z']; rw [List.getElem_append_left (by simp; omega)]; simp [hZk]
      have hZ'mem : ∀ x, x ∈ Z' ↔ x ∈ Z := fun x =>
        (List.perm_append_comm.trans (by rw [List.take_append_drop])).mem_iff
      have hWlen2 : 2 ≤ W.length := by
        have hpos := List.length_pos_of_ne_nil hWne
        by_contra hlt; have h1 : W.length = 1 := by omega
        have heq : W.head hWne = W.getLast hWne := by
          rw [List.head_eq_getElem_zero hWne, List.getLast_eq_getElem hWne]; congr 1; omega
        exact hcZ (hWhead ▸ heq ▸ hWlast)
      let Wpre := W.dropLast
      have hWpre_len : Wpre.length = W.length - 1 := List.length_dropLast
      have hWpre_ne : Wpre ≠ [] := fun h => by simp [h] at hWpre_len; omega
      have hWpre_disj : ∀ x ∈ Wpre, x ∉ Z' := by
        intro x hx hxZ'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hiW : i < W.length := by omega
        have hget : Wpre[i]'hi = W[i]'hiW := List.getElem_dropLast hi
        rw [hget] at hxZ'
        exact hWnoZ i hiW (by omega) ((hZ'mem _).mp hxZ')
      let Q : List {x : V // x ∈ B} := Wpre ++ Z'
      have hQnd : Q.Nodup :=
        List.nodup_append.mpr ⟨hWnd.sublist (List.dropLast_sublist W), hZ'cyc.2.1,
          fun a ha b hb heq => hWpre_disj a ha (heq ▸ hb)⟩
      have hQch : Q.IsChain GB.Adj := by
        rw [List.isChain_append]
        refine ⟨hWch.prefix (List.dropLast_prefix W), cf_cycle_isChain hZ'cyc, fun x hx y hy => ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast hWpre_ne] at hx
        rw [Option.mem_def, List.head?_eq_some_head hZ'ne] at hy
        rw [← Option.some.inj hx, ← Option.some.inj hy, hZ'head]
        rw [List.getLast_eq_getElem hWpre_ne, List.getLast_eq_getElem hWne]
        have h1 : Wpre[Wpre.length - 1]'(by omega) = W[W.length - 2]'(by omega) := by
          rw [List.getElem_dropLast]; congr 1; omega
        rw [h1]
        have hstep := List.isChain_iff_getElem.mp hWch (W.length - 2) (by omega)
        simpa [show W.length - 2 + 1 = W.length - 1 by omega] using hstep
      let P : List V := Q.map Subtype.val
      refine ⟨P, by simp only [P, Q, List.length_map, List.length_append, hWpre_len, hZ'len]; omega,
        hQnd.map Subtype.val_injective, ?_, ?_, ?_⟩
      · rw [List.isChain_iff_getElem]
        intro i hi; simp only [P, List.length_map] at hi; simp only [P, List.getElem_map]
        exact List.isChain_iff_getElem.mp hQch i hi
      · intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact a.2
      · intro hP
        have hQne : Q ≠ [] := fun h => hP (by simp [P, h])
        simp only [P, Q, List.head_map, List.head_append_of_ne_nil hWpre_ne,
          List.head_eq_getElem_zero hWpre_ne]
        have hget0 : Wpre[0]'(List.length_pos_of_ne_nil hWpre_ne) = W.head hWne := by
          rw [List.getElem_dropLast, List.head_eq_getElem_zero hWne]
        rw [hget0, hWhead]
  obtain ⟨P₁, hP1len, hP1nd, hP1ch, hP1mem, hP1head⟩ := hpath_from_comp u₀
  obtain ⟨P₂, hP2len, hP2nd, hP2ch, hP2mem, hP2head⟩ := hpath_from_comp v₀
  have hP1ne : P₁ ≠ [] := fun h => by simp [h] at hP1len
  have hP2ne : P₂ ≠ [] := fun h => by simp [h] at hP2len
  have hdisj_comp : Disjoint (compOf u₀) (compOf v₀) := by
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨hx1, hr1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, hr2⟩ := (Finset.mem_filter.mp h2).2
    exact hnotReach (hr1.trans hr2.symm)
  -- Glue `P₁.reverse ++ P₂.tail` into a simple path of length `≥ 11`!
  let L : List V := P₁.reverse ++ P₂.tail
  have hLlen : 11 ≤ L.length := by
    simp only [L, List.length_append, List.length_reverse, List.length_tail]; omega
  have hP2_tail_ne_c : ∀ x ∈ P₂.tail, x ≠ c := by
    cases h2eq : P₂ with
    | nil => exact (hP2ne h2eq).elim
    | cons p0 pt =>
      have hp0 : p0 = c := by simpa [h2eq] using hP2head hP2ne
      have hnd2 := List.nodup_cons.mp (h2eq ▸ hP2nd)
      intro x hx hxc; exact hnd2.1 (hp0.symm ▸ hxc ▸ hx)
  have hLnd : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hP1nd, hP2nd.sublist (List.tail_sublist P₂), fun a ha b hb heq => ?_⟩
    subst heq
    have ha1 := hP1mem a (List.mem_reverse.mp ha)
    have ha2 := hP2mem a (List.mem_of_mem_tail hb)
    have hne : a ≠ c := hP2_tail_ne_c a hb
    rcases Finset.mem_insert.mp ha1 with rfl | h1K
    · exact hne rfl
    · rcases Finset.mem_insert.mp ha2 with rfl | h2K
      · exact hne rfl
      · exact Finset.disjoint_left.mp hdisj_comp h1K h2K
  have hLch : L.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨cf_isChain_reverse hP1ch, hP2ch.suffix (List.tail_suffix P₂), fun x hx y hy => ?_⟩
    have hP1rev_ne : P₁.reverse ≠ [] := by simp [hP1ne]
    rw [Option.mem_def, List.getLast?_eq_some_getLast hP1rev_ne, List.getLast_reverse] at hx
    rw [← Option.some.inj hx, hP1head hP1ne]
    cases h2eq : P₂ with
    | nil => exact (hP2ne h2eq).elim
    | cons p0 pt =>
      have hp0 : p0 = c := by simpa [h2eq] using hP2head hP2ne
      cases hpt : pt with
      | nil => simp [h2eq, hpt] at hy
      | cons p1 pt' =>
        simp only [h2eq, hpt, List.tail_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hy, ← hp0]
        have h2ch : (p0 :: p1 :: pt').IsChain G.Adj := by rwa [← hpt, ← h2eq]
        exact (List.isChain_cons_cons.mp h2ch).1
  have hlt10 := hnoP10 L hLnd hLch
  omega

/-! #### Longest-Cycle Detour Lemma and Unified `L ∈ {6, 7}` Complement Independence -/

/-- **No-Long-Detour Lemma**: if `C` is a longest simple cycle of length `L`, and `Q` is a nonempty
simple path outside `C` connecting `C[a]` to `C[b]` (`a ≠ b`), then `Q.length + 1 ≤ d(a, b)`. -/
private lemma cf_no_long_detour {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C)
    (hmax : ∀ C' : List V, IsSimpleCycle G C' → C'.length ≤ C.length)
    (a b : Fin C.length) (hab : a ≠ b)
    (Q : List V) (hQne : Q ≠ []) (hQnd : Q.Nodup) (hQch : Q.IsChain G.Adj)
    (hQdisj : ∀ x ∈ Q, x ∉ C)
    (haQ : G.Adj C[a.1] (Q.head hQne)) (hQb : G.Adj (Q.getLast hQne) C[b.1]) :
    Q.length + 1 ≤ (b.1 + C.length - a.1) % C.length ∧
    Q.length + 1 ≤ (a.1 + C.length - b.1) % C.length := by
  let L := C.length
  have hL3 : 3 ≤ L := hC.1
  -- Helper: build a cycle of length `((y - x) % L) + 1 + R.length` from arc `x → y` and external path `R` (`y → x`).
  have hdir : ∀ (x y : Fin L), x ≠ y →
      ∀ (R : List V) (hRne : R ≠ []), R.Nodup → R.IsChain G.Adj → (∀ z ∈ R, z ∉ C) →
      G.Adj C[y.1] (R.head hRne) → G.Adj (R.getLast hRne) C[x.1] →
      ((y.1 + L - x.1) % L) + 1 + R.length ≤ L := by
    intro x y hxy R hRne hRnd hRch hRdisj hyR hRx
    let d := (y.1 + L - x.1) % L
    have hd_pos : 1 ≤ d := by
      dsimp only [d]
      by_cases hlt : x.1 < y.1
      · rw [show y.1 + L - x.1 = (y.1 - x.1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · have hne : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hd_lt : d < L := Nat.mod_lt _ (by omega)
    let C' := C.drop x.1 ++ C.take x.1
    have hC'cyc := cf_cycle_rotate hC x.1 x.2
    have hC'len : C'.length = L := by
      simp only [C', List.length_append, List.length_drop, List.length_take]; omega
    have hC'get : ∀ (j : ℕ) (hj : j < L), C'[j]'(by omega) = C[(j + x.1) % L]'(Nat.mod_lt _ (by omega)) := by
      intro j hj
      dsimp only [C']
      by_cases hlt : j < L - x.1
      · rw [List.getElem_append_left (by simp only [List.length_drop]; omega)]
        simp only [List.getElem_drop]; congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [List.getElem_append_right (by simp only [List.length_drop]; omega)]
        simp only [List.length_drop, List.getElem_take]; congr 1
        rw [show j + x.1 = (j - (L - x.1)) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let arc := C'.take (d + 1)
    have harc_len : arc.length = d + 1 := by simp [arc, hC'len]; omega
    have harc_ne : arc ≠ [] := fun h => by simp [h] at harc_len
    have harc_mem : ∀ z ∈ arc, z ∈ C := fun z hz =>
      (List.perm_append_comm.trans (by rw [List.take_append_drop])).mem_iff.mp (List.mem_of_mem_take hz)
    have harc_head : arc.head harc_ne = C[x.1] := by
      rw [List.head_eq_getElem_zero harc_ne]
      simp only [arc, List.getElem_take]
      rw [hC'get 0 (by omega)]; simp [Nat.mod_eq_of_lt x.2]
    have harc_last : arc.getLast harc_ne = C[y.1] := by
      rw [List.getLast_eq_getElem harc_ne]
      simp only [harc_len, arc, List.getElem_take, Nat.add_sub_cancel]
      rw [hC'get d hd_lt]
      congr 1
      dsimp only [d]
      rw [Nat.mod_add_mod, show y.1 + L - x.1 + x.1 = y.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]
    let Z := arc ++ R
    have hZlen : Z.length = d + 1 + R.length := by simp [Z, harc_len]
    have hZ3 : 3 ≤ Z.length := by have := List.length_pos_of_ne_nil hRne; omega
    have hZnd : Z.Nodup := List.nodup_append.mpr ⟨hC'cyc.2.1.sublist (List.take_sublist _ _), hRnd,
      fun u hu v hv heq => hRdisj v hv (heq ▸ harc_mem u hu)⟩
    have hZch : Z.IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨(cf_cycle_isChain hC'cyc).prefix (List.take_prefix _ _), hRch, fun u hu v hv => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast harc_ne] at hu
      rw [Option.mem_def, List.head?_eq_some_head hRne] at hv
      rw [← Option.some.inj hu, ← Option.some.inj hv, harc_last]; exact hyR
    have hZne : Z ≠ [] := fun h => by simp [h] at hZ3
    have hZclose : G.Adj (Z.getLast hZne) (Z.head hZne) := by
      rw [List.getLast_append_of_ne_nil _ hRne, List.head_append_of_ne_nil harc_ne, harc_head]
      exact hRx
    have hle := hmax Z (cf_isSimpleCycle_of_chain hZ3 hZnd hZch hZclose)
    omega
  have hsum_d : (b.1 + L - a.1) % L + (a.1 + L - b.1) % L = L := by
    have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [show b.1 + L - a.1 = (b.1 - a.1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show a.1 + L - b.1 = (a.1 - b.1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  have h1 := hdir b a hab.symm Q hQne hQnd hQch hQdisj haQ hQb
  have hQrev_ne : Q.reverse ≠ [] := by simp [hQne]
  have h2 := hdir a b hab Q.reverse hQrev_ne (List.nodup_reverse.mpr hQnd) (cf_isChain_reverse hQch)
    (fun z hz => hQdisj z (List.mem_reverse.mp hz))
    (by rw [List.head_reverse]; exact hQb.symm)
    (by rw [List.getLast_reverse]; exact haQ.symm)
  simp only [List.length_reverse] at h2
  change Q.length + 1 ≤ (b.1 + L - a.1) % L ∧ Q.length + 1 ≤ (a.1 + L - b.1) % L
  omega

/-- **Unified `L ∈ {6, 7}` Complement Independence**: in a 2-connected triangle-free graph `G` with
`δ ≥ 3` whose longest cycle `C` has length `L ∈ {6, 7}`, the complement `univ \ C` is independent. -/
private lemma cf_indep_compl_of_L_le_7 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : ∀ u v w : V, ¬(G.Adj u v ∧ G.Adj v w ∧ G.Adj w u))
    (hmin3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (h2conn : ∀ c : V, (G.induce ({c}ᶜ : Set V)).Connected)
    {C : List V} (hC : IsSimpleCycle G C)
    (hmax : ∀ C' : List V, IsSimpleCycle G C' → C'.length ≤ C.length)
    (hL67 : C.length = 6 ∨ C.length = 7) :
    ∀ u v : V, u ∉ C → v ∉ C → ¬G.Adj u v := by
  classical
  intro u₀ v₀ hu₀ hv₀ hu0v0
  let Cset : Finset V := C.toFinset
  let I : Finset V := Finset.univ \ Cset
  have hu0I : u₀ ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hu₀ (List.mem_toFinset.mp h)⟩
  have hv0I : v₀ ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hv₀ (List.mem_toFinset.mp h)⟩
  -- Connected component `D` of `u₀` in `G[I]`!
  let D : Finset V := I.filter fun x => ∃ hx : x ∈ I, (G.induce (I : Set V)).Reachable ⟨u₀, hu0I⟩ ⟨x, hx⟩
  have hu0D : u₀ ∈ D := Finset.mem_filter.mpr ⟨hu0I, hu0I, SimpleGraph.Reachable.refl _⟩
  have hv0D : v₀ ∈ D := Finset.mem_filter.mpr ⟨hv0I, hv0I, SimpleGraph.Adj.reachable (G := G.induce (I : Set V)) hu0v0⟩
  have hD2 : 2 ≤ D.card := by
    have hsub : ({u₀, v₀} : Finset V) ⊆ D := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu0D
      · rw [Finset.mem_singleton.mp hx']; exact hv0D
    have := Finset.card_le_card hsub; rw [Finset.card_pair hu0v0.ne] at this; exact this
  have hD_notC : ∀ x ∈ D, x ∉ C := fun x hx hxC =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (List.mem_toFinset.mpr hxC)
  have hD_closed : ∀ x ∈ D, ∀ y : V, G.Adj x y → y ∈ D ∨ y ∈ C := by
    intro x hx y hxy
    by_cases hyC : y ∈ C
    · exact Or.inr hyC
    · left
      have hyI : y ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hyC (List.mem_toFinset.mp h)⟩
      obtain ⟨hxI, hr⟩ := (Finset.mem_filter.mp hx).2
      have hadj : (G.induce (I : Set V)).Adj ⟨x, hxI⟩ ⟨y, hyI⟩ := hxy
      exact Finset.mem_filter.mpr ⟨hyI, hyI, hr.trans hadj.reachable⟩
  -- Helper: any two vertices in `D` are connected by a simple path inside `D`!
  have hD_path : ∀ x ∈ D, ∀ y ∈ D, ∃ (Q : List V) (hQ : Q ≠ []),
      Q.Nodup ∧ Q.IsChain G.Adj ∧ (∀ z ∈ Q, z ∈ D) ∧ Q.head hQ = x ∧ Q.getLast hQ = y := by
    intro x hx y hy
    obtain ⟨hxI, hrx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hyI, hry⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨w⟩ := hrx.symm.trans hry
    let p := w.toPath
    let Q := p.1.support.map Subtype.val
    have hQne : Q ≠ [] := fun h => p.1.support_ne_nil (List.map_eq_nil_iff.mp h)
    refine ⟨Q, hQne, p.2.support_nodup.map Subtype.val_injective, ?_, ?_, ?_, ?_⟩
    · have hwc : ∀ {a b : {z : V // z ∈ I}} (q : (G.induce (I : Set V)).Walk a b),
          (q.support.map Subtype.val).IsChain G.Adj := by
        intro a b q; induction q with
        | nil => simp
        | cons h r ih =>
          rw [Walk.support_cons, List.map_cons]
          cases r with
          | nil => exact List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩
          | cons h' r' => exact List.isChain_cons_cons.mpr ⟨h, ih⟩
      exact hwc p.1
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      have hxa : (G.induce (I : Set V)).Reachable ⟨x, hxI⟩ a := ⟨p.1.takeUntil a ha⟩
      exact Finset.mem_filter.mpr ⟨a.2, a.2, hrx.trans hxa⟩
    · simp only [Q, List.head_map, Walk.head_support]
    · simp only [Q, List.getLast_map, Walk.getLast_support]
  -- Helper from 2-connectivity: if `A ⊆ V` is nonempty and closed under edges outside `S`, then `S` has `≥ 2` vertices unless `A ∪ S = univ`!
  have hsep_ge2 : ∀ (A : Finset V) (S : Finset V), A.Nonempty → Disjoint A S →
      (∀ x ∈ A, ∀ y : V, G.Adj x y → y ∈ A ∨ y ∈ S) →
      (∃ z : V, z ∉ A ∧ z ∉ S) → 2 ≤ S.card := by
    intro A S hAne hdisj hcl ⟨z, hzA, hzS⟩
    by_contra hlt
    have hS1 : S.card ≤ 1 := by omega
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨c0, hc0⟩ : ∃ c0 : V, c0 ≠ a0 ∧ c0 ≠ z ∧ ∀ s ∈ S, s = c0 := by
      by_cases hSe : S.Nonempty
      · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (by have := Finset.card_pos.mpr hSe; omega : S.card = 1)
        exact ⟨s, fun h => Finset.disjoint_left.mp hdisj ha0 (hs ▸ h ▸ Finset.mem_singleton_self s),
          fun h => hzS (hs ▸ h ▸ Finset.mem_singleton_self s), fun x hx => Finset.mem_singleton.mp (hs ▸ hx)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hSe
        -- Pick ANY vertex `c0 ∉ {a0, z}` (`|V| ≥ |C| ≥ 6`)!
        have hC6 : 6 ≤ C.length := by omega
        have hcard6 : 6 ≤ Fintype.card V := by
          calc 6 ≤ C.length := hC6
            _ = C.toFinset.card := (List.toFinset_card_of_nodup hC.2.1).symm
            _ ≤ Fintype.card V := Finset.card_le_univ _
        have hrem : (Finset.univ \ ({a0, z} : Finset V)).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          have := Finset.card_le_two (a := a0) (b := z); omega
        obtain ⟨c0, hc0⟩ := hrem
        have hne := (Finset.mem_sdiff.mp hc0).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
        exact ⟨c0, hne.1, hne.2, fun x hx => (by simp [hSe] at hx)⟩
    obtain ⟨w⟩ := h2conn c0 ⟨a0, hc0.1.symm⟩ ⟨z, hc0.2.1.symm⟩
    have hstay : ∀ {p q : {x : V // x ≠ c0}}, (G.induce ({c0}ᶜ : Set V)).Walk p q → p.1 ∈ A → q.1 ∈ A := by
      intro p q walk
      induction walk with
      | nil => exact id
      | @cons p r q hadj _ ih =>
        intro hpA
        rcases hcl p.1 hpA r.1 hadj with hrA | hrS
        · exact ih hrA
        · exact (r.2 (hc0.2.2 r.1 hrS)).elim
    exact hzA (hstay w ha0)
  -- Find two distinct `u₁ ≠ u₂ ∈ D` with distinct neighbors `C[a] ≠ C[b]`!
  let NC : Finset V := Cset.filter fun x => ∃ u ∈ D, G.Adj u x
  have hNC_ge2 : 2 ≤ NC.card := by
    have hC6 : 6 ≤ Cset.card := by rw [List.toFinset_card_of_nodup hC.2.1]; omega
    -- Wait: could `NC = Cset`? Even then `2 ≤ 6 = Cset.card`!
    by_cases hsub : NC = Cset
    · rw [hsub]; omega
    · obtain ⟨z, hz⟩ : (Cset \ NC).Nonempty :=
        Finset.sdiff_nonempty.mpr fun h => hsub (Finset.Subset.antisymm (Finset.filter_subset _ _) h)
      obtain ⟨hzC, hzNC⟩ := Finset.mem_sdiff.mp hz
      refine hsep_ge2 D NC ⟨u₀, hu0D⟩
        (Finset.disjoint_left.mpr fun x hxD hxNC => hD_notC x hxD (List.mem_toFinset.mp (Finset.mem_filter.mp hxNC).1))
        (fun x hx y hxy => (hD_closed x hx y hxy).imp id fun hyC =>
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyC, x, hx, hxy⟩)
        ⟨z, fun h => hD_notC z h (List.mem_toFinset.mp hzC), hzNC⟩
  -- Also at least 2 distinct vertices of `D` have neighbors in `C`!
  let ND : Finset V := D.filter fun u => ∃ x ∈ Cset, G.Adj u x
  have hND_ge2 : 2 ≤ ND.card := by
    by_contra hlt
    have hND1 : ND.card ≤ 1 := by omega
    obtain ⟨u₁, hu₁⟩ : ∃ u₁ ∈ D, ∀ u ∈ ND, u = u₁ := by
      by_cases hne : ND.Nonempty
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by have := Finset.card_pos.mpr hne; omega : ND.card = 1)
        have huD : u ∈ D := (Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)).1
        exact ⟨u, huD, fun x hx => Finset.mem_singleton.mp (hu ▸ hx)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨u₀, hu0D, fun x hx => (by simp [hne] at hx)⟩
    obtain ⟨u₂, hu₂D, hu2ne⟩ : ∃ u₂ ∈ D, u₂ ≠ u₁ := by
      have hne : (D.erase u₁).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hu₁.1]; omega
      obtain ⟨u₂, hu₂⟩ := hne
      exact ⟨u₂, Finset.mem_of_mem_erase hu₂, (Finset.mem_erase.mp hu₂).1⟩
    obtain ⟨x₀, hx₀C⟩ : Cset.Nonempty := by
      have hC6 : 6 ≤ Cset.card := by dsimp only [Cset]; rw [List.toFinset_card_of_nodup hC.2.1]; omega
      exact Finset.card_pos.mp (by omega)
    obtain ⟨w⟩ := h2conn u₁ ⟨u₂, hu2ne⟩ ⟨x₀, fun h => hD_notC u₁ hu₁.1 (List.mem_toFinset.mp (h ▸ hx₀C))⟩
    have hstay : ∀ {p q : {x : V // x ≠ u₁}}, (G.induce ({u₁}ᶜ : Set V)).Walk p q → p.1 ∈ D → q.1 ∈ D := by
      intro p q walk
      induction walk with
      | nil => exact id
      | @cons p r q hadj _ ih =>
        intro hpD
        rcases hD_closed p.1 hpD r.1 hadj with hrD | hrC
        · exact ih hrD
        · have hpND : p.1 ∈ ND := Finset.mem_filter.mpr ⟨hpD, r.1, List.mem_toFinset.mpr hrC, hadj⟩
          exact (p.2 (hu₁.2 p.1 hpND)).elim
    exact hD_notC x₀ (hstay w hu₂D) (List.mem_toFinset.mp hx₀C)
  obtain ⟨u₁', hu1'ND, u₂', hu2'ND, hu12'⟩ := Finset.one_lt_card.mp (by omega : 1 < ND.card)
  obtain ⟨x₁', hx1'C, hu1'x1'⟩ := (Finset.mem_filter.mp hu1'ND).2
  obtain ⟨x₂', hx2'C, hu2'x2'⟩ := (Finset.mem_filter.mp hu2'ND).2
  have hex_match : ∃ (u₁ u₂ : V), u₁ ∈ D ∧ u₂ ∈ D ∧ u₁ ≠ u₂ ∧
      ∃ (a b : Fin C.length), a ≠ b ∧ G.Adj u₁ C[a.1] ∧ G.Adj u₂ C[b.1] := by
    have toIdx : ∀ x ∈ Cset, ∃ i : Fin C.length, C[i.1] = x := fun x hx => by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx); exact ⟨⟨idx, hidx⟩, rfl⟩
    by_cases hxeq : x₁' = x₂'
    · obtain ⟨x₃', hx3'NC, hx31⟩ : ∃ x₃' ∈ NC, x₃' ≠ x₁' := by
        have hx1NC : x₁' ∈ NC := Finset.mem_filter.mpr ⟨hx1'C, u₁', (Finset.mem_filter.mp hu1'ND).1, hu1'x1'⟩
        have hne : (NC.erase x₁').Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hx1NC]; omega
        obtain ⟨x₃', hx₃'⟩ := hne
        exact ⟨x₃', Finset.mem_of_mem_erase hx₃', (Finset.mem_erase.mp hx₃').1⟩
      obtain ⟨hx3'C, u₃', hu3'D, hu3'x3'⟩ := Finset.mem_filter.mp hx3'NC
      obtain ⟨a, ha⟩ := toIdx x₁' hx1'C
      obtain ⟨b, hb⟩ := toIdx x₃' hx3'C
      have hab : a ≠ b := fun h => hx31.symm (ha.symm.trans ((congrArg (fun k : Fin C.length => C[k.1]) h).trans hb))
      by_cases h31 : u₃' = u₁'
      · exact ⟨u₂', u₃', (Finset.mem_filter.mp hu2'ND).1, hu3'D, fun h => hu12' (h31.symm.trans h.symm),
          a, b, hab, ha.symm ▸ hxeq ▸ hu2'x2', hb.symm ▸ hu3'x3'⟩
      · exact ⟨u₁', u₃', (Finset.mem_filter.mp hu1'ND).1, hu3'D, Ne.symm h31,
          a, b, hab, ha.symm ▸ hu1'x1', hb.symm ▸ hu3'x3'⟩
    · obtain ⟨a, ha⟩ := toIdx x₁' hx1'C
      obtain ⟨b, hb⟩ := toIdx x₂' hx2'C
      have hab : a ≠ b := fun h => hxeq (ha.symm.trans ((congrArg (fun k : Fin C.length => C[k.1]) h).trans hb))
      exact ⟨u₁', u₂', (Finset.mem_filter.mp hu1'ND).1, (Finset.mem_filter.mp hu2'ND).1, hu12',
        a, b, hab, ha.symm ▸ hu1'x1', hb.symm ▸ hu2'x2'⟩
  obtain ⟨u₁, u₂, hu1D, hu2D, hu12, a, b, hab, hu1a, hu2b⟩ := hex_match
  -- Shortest path in `D` between `u₁` and `u₂` has `length ≥ 2`, forcing `dist(a, b) = 3`!
  obtain ⟨Q12, hQ12ne, hQ12nd, hQ12ch, hQ12D, hQ12h, hQ12l⟩ := hD_path u₁ hu1D u₂ hu2D
  have hQ12_ge2 : 2 ≤ Q12.length := by
    have hpos := List.length_pos_of_ne_nil hQ12ne
    by_contra hlt; have h1 : Q12.length = 1 := by omega
    have : Q12.head hQ12ne = Q12.getLast hQ12ne := by
      rw [List.head_eq_getElem_zero hQ12ne, List.getLast_eq_getElem hQ12ne]; congr 1; omega
    exact hu12 (hQ12h.symm.trans (this.trans hQ12l))
  have hdab := cf_no_long_detour hC hmax a b hab Q12 hQ12ne hQ12nd hQ12ch
    (fun z hz => hD_notC z (hQ12D z hz)) (hQ12h.symm ▸ hu1a.symm) (hQ12l.symm ▸ hu2b)
  -- Rotate `C` (swapping `u₁, u₂` if needed) so that `(a, b) = (0, 3)`!
  have hex_rot : ∃ (C' : List V) (hC'len : C'.length = C.length), IsSimpleCycle G C' ∧ (∀ z, z ∈ C' ↔ z ∈ C) ∧
      ∃ (p₁ p₂ : V), p₁ ∈ D ∧ p₂ ∈ D ∧ p₁ ≠ p₂ ∧
        G.Adj p₁ (C'[0]'(by omega)) ∧ G.Adj p₂ (C'[3]'(by omega)) := by
    let L := C.length
    have hsum_d : (b.1 + C.length - a.1) % C.length + (a.1 + C.length - b.1) % C.length = C.length := by
      have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [show b.1 + C.length - a.1 = (b.1 - a.1) + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show a.1 + C.length - b.1 = (a.1 - b.1) + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
    have hmk : ∀ (s t : Fin C.length) (p₁ p₂ : V), p₁ ∈ D → p₂ ∈ D → p₁ ≠ p₂ →
        G.Adj p₁ C[s.1] → G.Adj p₂ C[t.1] → (t.1 + C.length - s.1) % C.length = 3 →
        ∃ (C' : List V) (hC'len : C'.length = C.length), IsSimpleCycle G C' ∧ (∀ z, z ∈ C' ↔ z ∈ C) ∧
          ∃ (q₁ q₂ : V), q₁ ∈ D ∧ q₂ ∈ D ∧ q₁ ≠ q₂ ∧
            G.Adj q₁ (C'[0]'(by omega)) ∧ G.Adj q₂ (C'[3]'(by omega)) := by
      intro s t p₁ p₂ hp1 hp2 hp12 hps hpt hdist3
      let C' := C.drop s.1 ++ C.take s.1
      have hC'len : C'.length = C.length := by
        simp only [C', List.length_append, List.length_drop, List.length_take]; omega
      have hget : ∀ (j : ℕ) (hj : j < C.length), C'[j]'(by omega) = C[(j + s.1) % C.length]'(Nat.mod_lt _ (by omega)) := by
        intro j hj; dsimp only [C']
        by_cases hlt : j < C.length - s.1
        · rw [List.getElem_append_left (by simp only [List.length_drop]; omega)]
          simp only [List.getElem_drop]; congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [List.getElem_append_right (by simp only [List.length_drop]; omega)]
          simp only [List.length_drop, List.getElem_take]; congr 1
          rw [show j + s.1 = (j - (C.length - s.1)) + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h0 : C'[0]'(by omega) = C[s.1] := by rw [hget 0 (by omega)]; simp [Nat.mod_eq_of_lt s.2]
      have h3 : C'[3]'(by omega) = C[t.1] := by
        rw [hget 3 (by omega)]; congr 1
        rw [← hdist3, Nat.mod_add_mod, show t.1 + C.length - s.1 + s.1 = t.1 + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
      refine ⟨C', hC'len, cf_cycle_rotate hC s.1 s.2,
        fun z => (List.perm_append_comm.trans (by rw [List.take_append_drop])).mem_iff,
        p₁, p₂, hp1, hp2, hp12, h0.symm ▸ hps, h3.symm ▸ hpt⟩
    by_cases h3a : (b.1 + C.length - a.1) % C.length = 3
    · exact hmk a b u₁ u₂ hu1D hu2D hu12 hu1a hu2b h3a
    · exact hmk b a u₂ u₁ hu2D hu1D hu12.symm hu2b hu1a (by omega)
  obtain ⟨C', hC'len, hC'cyc, hC'mem, p₁, p₂, hp1D, hp2D, hp12, hp1_0, hp2_3⟩ := hex_rot
  have hmax' : ∀ Z : List V, IsSimpleCycle G Z → Z.length ≤ C'.length := fun Z hZ => hC'len.symm ▸ hmax Z hZ
  have hD_notC' : ∀ z ∈ D, z ∉ C' := fun z hz hz' => hD_notC z hz ((hC'mem z).mp hz')
  let c0 : V := C'[0]'(by omega)
  let c3 : V := C'[3]'(by omega)
  -- Show EVERY `v ∈ D` has `N_{C'}(v) ⊆ {c0, c3}`!
  have hD_only_03 : ∀ v ∈ D, ∀ r : Fin C'.length, G.Adj v C'[r.1] → r.1 = 0 ∨ r.1 = 3 := by
    intro v hvD r hvr
    by_contra hnot
    push Not at hnot
    -- Direct detour elimination helper!
    have hkill : ∀ (idx : Fin C'.length) (q : V), q ∈ D → q ≠ v → idx ≠ r → G.Adj q C'[idx.1] →
        (r.1 + C'.length - idx.1) % C'.length ≤ 2 ∨ (idx.1 + C'.length - r.1) % C'.length ≤ 2 → False := by
      intro idx q hqD hqv hne_ri hqidx hdist2
      obtain ⟨Q, hQne, hQnd, hQch, hQD, hQh, hQl⟩ := hD_path q hqD v hvD
      have hQge2 : 2 ≤ Q.length := by
        have hpos := List.length_pos_of_ne_nil hQne
        by_contra hlt; have h1 : Q.length = 1 := by omega
        have : Q.head hQne = Q.getLast hQne := by
          rw [List.head_eq_getElem_zero hQne, List.getLast_eq_getElem hQne]; congr 1; omega
        exact hqv (hQh.symm.trans (this.trans hQl))
      have hd := cf_no_long_detour hC'cyc hmax' idx r hne_ri Q hQne hQnd hQch
        (fun z hz => hD_notC' z (hQD z hz)) (hQh.symm ▸ hqidx.symm) (hQl.symm ▸ hvr)
      omega
    let i0 : Fin C'.length := ⟨0, by omega⟩
    let i3 : Fin C'.length := ⟨3, by omega⟩
    have hi0r : i0 ≠ r := fun h => hnot.1 (congrArg Fin.val h).symm
    have hi3r : i3 ≠ r := fun h => hnot.2 (congrArg Fin.val h).symm
    rcases hL67 with hL6 | hL7
    · have hC'6 : C'.length = 6 := by omega
      have hmod_le2 : ∀ a b : ℕ, a < 6 → b < 6 → (a = 0 ∨ a = 3) → b ≠ 0 → b ≠ 3 →
          (b + C'.length - a) % C'.length ≤ 2 ∨ (a + C'.length - b) % C'.length ≤ 2 := by
        intro a b ha hb ha03 hb0 hb3
        have e1 : (b + C'.length - a) % C'.length = (b + 6 - a) % 6 :=
          congrArg (fun n => (b + n - a) % n) hC'6
        have e2 : (a + C'.length - b) % C'.length = (a + 6 - b) % 6 :=
          congrArg (fun n => (a + n - b) % n) hC'6
        rw [e1, e2]; omega
      have hne_one : p₁ ≠ v ∨ p₂ ≠ v := by
        by_cases h1 : p₁ = v
        · exact Or.inr (fun h2 => hp12 (h1.trans h2.symm))
        · exact Or.inl h1
      rcases hne_one with h1 | h2
      · exact hkill i0 p₁ hp1D h1 hi0r hp1_0 (hmod_le2 0 r.1 (by omega) (by omega) (Or.inl rfl) hnot.1 hnot.2)
      · exact hkill i3 p₂ hp2D h2 hi3r hp2_3 (hmod_le2 3 r.1 (by omega) (by omega) (Or.inr rfl) hnot.1 hnot.2)
    · have hC'7 : C'.length = 7 := by omega
      have hrlt : r.1 < 7 := by omega
      have hne0 : r.1 ≠ 0 := hnot.1; have hne3 : r.1 ≠ 3 := hnot.2
      have hmod7 : ∀ a b : ℕ, (b + C'.length - a) % C'.length = (b + 7 - a) % 7 := fun a b =>
        congrArg (fun n => (b + n - a) % n) hC'7
      by_cases hr16 : r.1 = 1 ∨ r.1 = 6
      · have hp1v : p₁ ≠ v := by
          intro hEq; subst hEq
          have hadj0r : G.Adj C'[0] C'[r.1] := by
            rcases hr16 with hr1 | hr6
            · have hv := hC'cyc.2.2 i0
              have : (0 + 1) % C'.length = r.1 := (congrArg (fun n => (0 + 1) % n) hC'7).trans (by omega)
              simpa only [i0, this] using hv
            · have hv := (hC'cyc.2.2 r).symm
              have : (r.1 + 1) % C'.length = 0 := (congrArg (fun n => (r.1 + 1) % n) hC'7).trans (by omega)
              simpa only [this] using hv
          exact htri p₁ c0 C'[r.1] ⟨hp1_0, hadj0r, hvr.symm⟩
        refine hkill i0 p₁ hp1D hp1v hi0r hp1_0 ?_
        dsimp only [i0]; rw [hmod7 0 r.1, hmod7 r.1 0]; omega
      · by_cases hr24 : r.1 = 2 ∨ r.1 = 4
        · have hp2v : p₂ ≠ v := by
            intro hEq; subst hEq
            have hadj3r : G.Adj C'[3] C'[r.1] := by
              rcases hr24 with hr2 | hr4
              · have hv := (hC'cyc.2.2 r).symm
                have : (r.1 + 1) % C'.length = 3 := (congrArg (fun n => (r.1 + 1) % n) hC'7).trans (by omega)
                simpa only [this] using hv
              · have hv := hC'cyc.2.2 i3
                have : (3 + 1) % C'.length = r.1 := (congrArg (fun n => (3 + 1) % n) hC'7).trans (by omega)
                simpa only [i3, this] using hv
            exact htri p₂ c3 C'[r.1] ⟨hp2_3, hadj3r, hvr.symm⟩
          refine hkill i3 p₂ hp2D hp2v hi3r hp2_3 ?_
          dsimp only [i3]; rw [hmod7 3 r.1, hmod7 r.1 3]; omega
        · have hr5 : r.1 = 5 := by omega
          by_cases h1 : p₁ = v
          · have h2 : p₂ ≠ v := fun h => hp12 (h1.trans h.symm)
            refine hkill i3 p₂ hp2D h2 hi3r hp2_3 ?_
            dsimp only [i3]; rw [hmod7 3 r.1, hmod7 r.1 3]; omega
          · refine hkill i0 p₁ hp1D h1 hi0r hp1_0 ?_
            dsimp only [i0]; rw [hmod7 0 r.1, hmod7 r.1 0]; omega
  -- Define `X := N_D(c0)` and `Y := N_D(c3)`. No simple path in `D` of length `≥ 3` connects `X` to `Y`!
  let X : Finset V := D.filter fun u => G.Adj u c0
  let Y : Finset V := D.filter fun u => G.Adj u c3
  have hp1X : p₁ ∈ X := Finset.mem_filter.mpr ⟨hp1D, hp1_0⟩
  have hp2Y : p₂ ∈ Y := Finset.mem_filter.mpr ⟨hp2D, hp2_3⟩
  have hno_path3 : ∀ (Q : List V) (hQ : Q ≠ []), 3 ≤ Q.length → Q.Nodup → Q.IsChain G.Adj →
      (∀ z ∈ Q, z ∈ D) → Q.head hQ ∈ X → Q.getLast hQ ∈ Y → False := by
    intro Q hQ hQ3 hQnd hQch hQD hQh hQl
    let i0 : Fin C'.length := ⟨0, by omega⟩
    let i3 : Fin C'.length := ⟨3, by omega⟩
    have h03 : i0 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i0, i3] at this; omega
    have hd := cf_no_long_detour hC'cyc hmax' i0 i3 h03 Q hQ hQnd hQch
      (fun z hz => hD_notC' z (hQD z hz))
      (Finset.mem_filter.mp hQh).2.symm (Finset.mem_filter.mp hQl).2
    have hd3 : (3 + C'.length) % C'.length = 3 := by
      rcases hL67 with h | h
      · exact (congrArg (fun n => (3 + n) % n) (by omega : C'.length = 6)).trans rfl
      · exact (congrArg (fun n => (3 + n) % n) (by omega : C'.length = 7)).trans rfl
    have h1 := hd.1
    dsimp [i0, i3] at h1
    rw [hd3] at h1
    omega
  have hD_nbr_sub : ∀ u ∈ D, ∀ y : V, G.Adj u y → y ∈ D ∨ y = c0 ∨ y = c3 := by
    intro u huD y huy
    rcases hD_closed u huD y huy with hyD | hyC
    · exact Or.inl hyD
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((hC'mem y).mpr hyC)
      rcases hD_only_03 u huD ⟨idx, hidx⟩ huy with h0 | h3
      · exact Or.inr (Or.inl (by congr 1))
      · exact Or.inr (Or.inr (by congr 1))
  -- Split into `D ⊆ X ∪ Y` vs `∃ w₀ ∈ D \ (X ∪ Y)`!
  by_cases hDsub : D ⊆ X ∪ Y
  · have hXind : ∀ a ∈ X, ∀ b ∈ X, ¬G.Adj a b := fun a ha b hb hab =>
      htri a b c0 ⟨hab, (Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp ha).2.symm⟩
    have hYind : ∀ a ∈ Y, ∀ b ∈ Y, ¬G.Adj a b := fun a ha b hb hab =>
      htri a b c3 ⟨hab, (Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp ha).2.symm⟩
    have hdisjXY : Disjoint X Y := by
      refine Finset.disjoint_left.mpr fun z hzX hzY => ?_
      have hzD : z ∈ D := (Finset.mem_filter.mp hzX).1
      -- `D` is connected with `|D| ≥ 2`, so `z` has a neighbor `w ∈ D`!
      obtain ⟨w₀, hw₀D, hwz⟩ : ∃ w₀ ∈ D, w₀ ≠ z := by
        have hne : (D.erase z).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hzD]; omega
        obtain ⟨w₀, hw₀⟩ := hne; exact ⟨w₀, Finset.mem_of_mem_erase hw₀, (Finset.mem_erase.mp hw₀).1⟩
      obtain ⟨Q, hQne, _, hQch, hQD, hQh, hQl⟩ := hD_path z hzD w₀ hw₀D
      cases Q with
      | nil => exact (hQne rfl).elim
      | cons q0 qt =>
        cases qt with
        | nil => exact hwz (hQl.symm.trans hQh)
        | cons q1 qt' =>
          have hq0 : q0 = z := hQh
          have hadj : G.Adj z q1 := hq0 ▸ (List.isChain_cons_cons.mp hQch).1
          have hq1D : q1 ∈ D := hQD q1 (by simp)
          rcases Finset.mem_union.mp (hDsub hq1D) with hq1X | hq1Y
          · exact hXind z hzX q1 hq1X hadj
          · exact hYind z hzY q1 hq1Y hadj
    have hXdegY : ∀ x ∈ X, 2 ≤ (Y.filter (G.Adj x)).card := by
      intro x hxX
      have hxD := (Finset.mem_filter.mp hxX).1
      have hxnotY : x ∉ Y := Finset.disjoint_left.mp hdisjXY hxX
      have hsub : Finset.univ.filter (G.Adj x) ⊆ insert c0 (Y.filter (G.Adj x)) := by
        intro y hy
        have hxy : G.Adj x y := (Finset.mem_filter.mp hy).2
        rcases hD_nbr_sub x hxD y hxy with hyD | rfl | rfl
        · rcases Finset.mem_union.mp (hDsub hyD) with hyX | hyY
          · exact (hXind x hxX y hyX hxy).elim
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyY, hxy⟩)
        · exact Finset.mem_insert_self _ _
        · exact (hxnotY (Finset.mem_filter.mpr ⟨hxD, hxy⟩)).elim
      have h3 := hmin3 x
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      omega
    have hYdegX : ∀ y ∈ Y, 2 ≤ (X.filter (G.Adj y)).card := by
      intro y hyY
      have hyD := (Finset.mem_filter.mp hyY).1
      have hynotX : y ∉ X := Finset.disjoint_right.mp hdisjXY hyY
      have hsub : Finset.univ.filter (G.Adj y) ⊆ insert c3 (X.filter (G.Adj y)) := by
        intro x hx
        have hyx : G.Adj y x := (Finset.mem_filter.mp hx).2
        rcases hD_nbr_sub y hyD x hyx with hxD | rfl | rfl
        · rcases Finset.mem_union.mp (hDsub hxD) with hxX | hxY
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxX, hyx⟩)
          · exact (hYind y hyY x hxY hyx).elim
        · exact (hynotX (Finset.mem_filter.mpr ⟨hyD, hyx⟩)).elim
        · exact Finset.mem_insert_self _ _
      have h3 := hmin3 y
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      omega
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by have := hXdegY p₁ hp1X; omega : 0 < (Y.filter (G.Adj p₁)).card)
    obtain ⟨hy1Y, hp1y1⟩ := Finset.mem_filter.mp hy₁
    have hX2 : ((X.filter (G.Adj y₁)).erase p₁).Nonempty := by
      rw [← Finset.card_pos]
      have := hYdegX y₁ hy1Y
      have := Finset.card_erase_le (a := p₁) (s := X.filter (G.Adj y₁))
      by_cases hm : p₁ ∈ X.filter (G.Adj y₁)
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    obtain ⟨x₂, hx₂⟩ := hX2
    have hx2ne : x₂ ≠ p₁ := (Finset.mem_erase.mp hx₂).1
    obtain ⟨hx2X, hy1x2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hx₂)
    have hY2 : ((Y.filter (G.Adj x₂)).erase y₁).Nonempty := by
      rw [← Finset.card_pos]
      have := hXdegY x₂ hx2X
      by_cases hm : y₁ ∈ Y.filter (G.Adj x₂)
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    obtain ⟨y₂, hy₂⟩ := hY2
    have hy2ne : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂).1
    obtain ⟨hy2Y, hx2y2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy₂)
    have hne_XY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hdisjXY hx (h ▸ hy)
    refine hno_path3 [p₁, y₁, x₂, y₂] (by simp) (by simp) ?_ ?_ ?_ hp1X hy2Y
    · simp [hne_XY p₁ hp1X y₁ hy1Y, hx2ne.symm, hne_XY p₁ hp1X y₂ hy2Y,
        (hne_XY x₂ hx2X y₁ hy1Y).symm, hy2ne.symm, hne_XY x₂ hx2X y₂ hy2Y]
    · exact List.isChain_cons_cons.mpr ⟨hp1y1, List.isChain_cons_cons.mpr ⟨hy1x2,
        List.isChain_cons_cons.mpr ⟨hx2y2, List.isChain_singleton _⟩⟩⟩
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hp1D
      · exact (Finset.mem_filter.mp hy1Y).1
      · exact (Finset.mem_filter.mp hx2X).1
      · exact (Finset.mem_filter.mp hy2Y).1
  · -- Subcase 2: `∃ w₀ ∈ D \ (X ∪ Y)`!
    let R : Finset V := D \ (X ∪ Y)
    have hRne : R.Nonempty := Finset.sdiff_nonempty.mpr hDsub
    obtain ⟨w₀, hw₀R⟩ := hRne
    let C₀ : Finset V := R.filter fun z => ∃ hz : z ∈ R, (G.induce (R : Set V)).Reachable ⟨w₀, hw₀R⟩ ⟨z, hz⟩
    have hw0C0 : w₀ ∈ C₀ := Finset.mem_filter.mpr ⟨hw₀R, hw₀R, SimpleGraph.Reachable.refl _⟩
    let B : Finset V := (X ∪ Y).filter fun b => ∃ z ∈ C₀, G.Adj b z
    have hC0_closed : ∀ z ∈ C₀, ∀ y : V, G.Adj z y → y ∈ C₀ ∨ y ∈ B := by
      intro z hzC0 y hzy
      have hzR : z ∈ R := (Finset.mem_filter.mp hzC0).1
      have hzD : z ∈ D := (Finset.mem_sdiff.mp hzR).1
      have hznotXY : z ∉ X ∪ Y := (Finset.mem_sdiff.mp hzR).2
      rcases hD_nbr_sub z hzD y hzy with hyD | rfl | rfl
      · by_cases hyXY : y ∈ X ∪ Y
        · exact Or.inr (Finset.mem_filter.mpr ⟨hyXY, z, hzC0, hzy.symm⟩)
        · left
          have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyD, hyXY⟩
          obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hzC0).2
          have hadj : (G.induce (R : Set V)).Adj ⟨z, hzR⟩ ⟨y, hyR⟩ := hzy
          exact Finset.mem_filter.mpr ⟨hyR, hyR, hr.trans hadj.reachable⟩
      · exact (hznotXY (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzD, hzy⟩))).elim
      · exact (hznotXY (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzD, hzy⟩))).elim
    have hC0_disj_B : Disjoint C₀ B := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    have hB_ge2 : 2 ≤ B.card := by
      refine hsep_ge2 C₀ B ⟨w₀, hw0C0⟩ hC0_disj_B hC0_closed ⟨c0, ?_, ?_⟩
      · intro h; exact hD_notC' c0 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1 (List.getElem_mem _)
      · intro h
        have hc0D : c0 ∈ D := by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp h).1 with p | p <;> exact (Finset.mem_filter.mp p).1
        exact hD_notC' c0 hc0D (List.getElem_mem _)
    -- Helper: connect any two `b₁ ≠ b₂ ∈ B` through `C₀`!
    have hC0_path : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
        ∃ (W : List V) (hW : W ≠ []), 1 ≤ W.length ∧ W.Nodup ∧ W.IsChain G.Adj ∧
          (∀ z ∈ W, z ∈ C₀) ∧ G.Adj b₁ (W.head hW) ∧ G.Adj (W.getLast hW) b₂ := by
      intro b₁ hb₁ b₂ hb₂ _
      obtain ⟨z₁, hz1C0, hb1z1⟩ := (Finset.mem_filter.mp hb₁).2
      obtain ⟨z₂, hz2C0, hb2z2⟩ := (Finset.mem_filter.mp hb₂).2
      obtain ⟨hz1R, hr1⟩ := (Finset.mem_filter.mp hz1C0).2
      obtain ⟨hz2R, hr2⟩ := (Finset.mem_filter.mp hz2C0).2
      obtain ⟨w⟩ := hr1.symm.trans hr2
      let p := w.toPath
      let W := p.1.support.map Subtype.val
      have hWne : W ≠ [] := fun h => p.1.support_ne_nil (List.map_eq_nil_iff.mp h)
      refine ⟨W, hWne, List.length_pos_of_ne_nil hWne, p.2.support_nodup.map Subtype.val_injective, ?_, ?_, ?_, ?_⟩
      · have hwc : ∀ {a b : {z : V // z ∈ R}} (q : (G.induce (R : Set V)).Walk a b),
            (q.support.map Subtype.val).IsChain G.Adj := by
          intro a b q; induction q with
          | nil => simp
          | cons h r ih =>
            rw [Walk.support_cons, List.map_cons]
            cases r with
            | nil => exact List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩
            | cons h' r' => exact List.isChain_cons_cons.mpr ⟨h, ih⟩
        exact hwc p.1
      · intro z hz
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
        exact Finset.mem_filter.mpr ⟨a.2, a.2, hr1.trans ⟨p.1.takeUntil a ha⟩⟩
      · simp only [W, List.head_map, Walk.head_support]; exact hb1z1
      · simp only [W, List.getLast_map, Walk.getLast_support]; exact hb2z2.symm
    -- If `∃ x ∈ B ∩ X, ∃ y ∈ B ∩ Y` with `x ≠ y`, `x :: W ++ [y]` is a path of length `≥ 3` from `X` to `Y`!
    have hno_cross_B : ∀ x ∈ B, x ∈ X → ∀ y ∈ B, y ∈ Y → x ≠ y → False := by
      intro x hxB hxX y hyB hyY hxy
      obtain ⟨W, hWne, hW1, hWnd, hWch, hWC0, hxW, hWy⟩ := hC0_path x hxB y hyB hxy
      have hxnotW : x ∉ W := fun h => Finset.disjoint_left.mp hC0_disj_B (hWC0 x h) hxB
      have hynotW : y ∉ W := fun h => Finset.disjoint_left.mp hC0_disj_B (hWC0 y h) hyB
      let Q := x :: (W ++ [y])
      have hQne : Q ≠ [] := List.cons_ne_nil _ _
      have hQnd : Q.Nodup := List.nodup_cons.mpr ⟨by simp [hxnotW, hxy],
        List.nodup_append.mpr ⟨hWnd, List.nodup_singleton y, fun a ha b hb heq => by
          rw [List.mem_singleton.mp hb] at heq; exact hynotW (heq ▸ ha)⟩⟩
      have hQch : Q.IsChain G.Adj := by
        have hWy_ch : (W ++ [y]).IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hWch, List.isChain_singleton y, fun a ha b hb => ?_⟩
          rw [Option.mem_def, List.getLast?_eq_some_getLast hWne] at ha
          simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hb
          rw [← Option.some.inj ha, ← hb]; exact hWy
        cases hWeq : W with
        | nil => exact (hWne hWeq).elim
        | cons w1 wt =>
          have hw1 : w1 = W.head hWne := by simp [hWeq]
          dsimp only [Q]; rw [hWeq]
          exact List.isChain_cons_cons.mpr ⟨hw1.symm ▸ hxW, by simpa [hWeq] using hWy_ch⟩
      have hWy_ne : W ++ [y] ≠ [] := List.append_ne_nil_of_right_ne_nil W (List.cons_ne_nil y [])
      refine hno_path3 Q hQne (by simp [Q]; omega) hQnd hQch ?_ (by simp [Q, hxX])
        (by dsimp only [Q]; rw [List.getLast_cons hWy_ne, List.getLast_append_of_ne_nil _ (List.cons_ne_nil y [])]; exact hyY)
      intro z hz
      simp only [Q, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | hzW | rfl
      · exact (Finset.mem_filter.mp hxX).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hWC0 z hzW)).1).1
      · exact (Finset.mem_filter.mp hyY).1
    -- Hence `B ⊆ X \ Y` OR `B ⊆ Y \ X`! Use a symmetric helper to kill both at once!
    have hone_side : ∀ (S₁ S₂ : Finset V), S₁ ⊆ D → S₂ ⊆ D → S₂.Nonempty →
        B ⊆ S₁ → Disjoint B S₂ → Disjoint C₀ S₂ →
        (∀ (Q : List V) (hQ : Q ≠ []), 3 ≤ Q.length → Q.Nodup → Q.IsChain G.Adj →
          (∀ z ∈ Q, z ∈ D) → Q.head hQ ∈ S₁ → Q.getLast hQ ∈ S₂ → False) → False := by
      intro S₁ S₂ hS1D hS2D ⟨y₀, hy0S2⟩ hBS1 hdisjBS2 hdisjC0S2 hkill3
      obtain ⟨b₀, hb₀B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      obtain ⟨Q₀, hQ0ne, _, hQ0ch, hQ0D, hQ0h, hQ0l⟩ := hD_path b₀ (hS1D (hBS1 hb₀B)) y₀ (hS2D hy0S2)
      let RD (a b : V) : Prop := a ∈ D ∧ b ∈ D ∧ G.Adj a b
      have hQ0_RD : Q₀.IsChain RD := by
        rw [List.isChain_iff_getElem]
        intro i hi
        exact ⟨hQ0D _ (List.getElem_mem _), hQ0D _ (List.getElem_mem _), List.isChain_iff_getElem.mp hQ0ch i hi⟩
      obtain ⟨Q, hQne, hQnd, hQ_RD, hQheadB, hQlastS2, hQnoB, _, _⟩ :=
        cf_exists_min_chain RD (fun a => a ∈ B) (fun a => a ∈ S₂)
          ⟨Q₀, hQ0ne, hQ0_RD, hQ0h.symm ▸ hb₀B, hQ0l.symm ▸ hy0S2⟩
      have hQlen2 : 2 ≤ Q.length := by
        have hpos := List.length_pos_of_ne_nil hQne
        by_contra hlt; have h1 : Q.length = 1 := by omega
        have heq : Q.head hQne = Q.getLast hQne := by
          rw [List.head_eq_getElem_zero hQne, List.getLast_eq_getElem hQne]; congr 1; omega
        exact Finset.disjoint_left.mp hdisjBS2 hQheadB (heq ▸ hQlastS2)
      have hQch : Q.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]; intro i hi; exact (List.isChain_iff_getElem.mp hQ_RD i hi).2.2
      have hQD : ∀ z ∈ Q, z ∈ D := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
        by_cases hilt : i + 1 < Q.length
        · exact (List.isChain_iff_getElem.mp hQ_RD i hilt).1
        · have hprev : i - 1 + 1 < Q.length := by omega
          have hstep := List.isChain_iff_getElem.mp hQ_RD (i - 1) hprev
          simpa [show i - 1 + 1 = i by omega] using hstep.2.1
      -- `Q` cannot intersect `C₀` (any index in `C₀` stays in `C₀` until hitting `B` at index `> 0`, impossible)!
      have hQ_disj_C0 : ∀ z ∈ Q, z ∉ C₀ := by
        have hstay : ∀ (k : ℕ) (hk : k < Q.length), Q[k]'hk ∈ C₀ →
            ∀ (j : ℕ) (hj : j < Q.length), k ≤ j → Q[j]'hj ∈ C₀ := by
          intro k hk hkC0 j
          induction j with
          | zero =>
            intro hj hkj
            have heq : Q[k]'hk = Q[0]'hj := by congr 1; omega
            rwa [← heq]
          | succ j' ih =>
            intro hj hkj
            by_cases hkeq : k = j' + 1
            · subst hkeq; exact hkC0
            · have hj'C0 := ih (by omega) (by omega)
              have hadj := List.isChain_iff_getElem.mp hQch j' hj
              rcases hC0_closed _ hj'C0 _ hadj with hC0' | hB'
              · exact hC0'
              · exact (hQnoB (j' + 1) hj (Nat.succ_pos j') hB').elim
        intro z hzQ hzC0
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hzQ
        have hlastC0 := hstay k hk hzC0 (Q.length - 1) (by omega) (by omega)
        have hlastEq : Q[Q.length - 1]'(by omega) = Q.getLast hQne := (List.getLast_eq_getElem hQne).symm
        exact Finset.disjoint_left.mp hdisjC0S2 (hlastEq ▸ hlastC0) hQlastS2
      -- Pick `b' ∈ B \ {Q.head hQne}` (`2 ≤ B.card`) and glue `(b' :: W) ++ Q`!
      have hb'ne : (B.erase (Q.head hQne)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hQheadB]; omega
      obtain ⟨b', hb'er⟩ := hb'ne
      have hb'ne_head : b' ≠ Q.head hQne := (Finset.mem_erase.mp hb'er).1
      have hb'B : b' ∈ B := Finset.mem_of_mem_erase hb'er
      have hb'notQ : b' ∉ Q := by
        intro hm; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        by_cases hi0 : i = 0
        · subst hi0; exact hb'ne_head (List.head_eq_getElem_zero hQne).symm
        · exact hQnoB i hi (by omega) hb'B
      obtain ⟨W, hWne, hW1, hWnd, hWch, hWC0, hb'W, hWhead⟩ := hC0_path b' hb'B (Q.head hQne) hQheadB hb'ne_head
      have hb'notW : b' ∉ W := fun h => Finset.disjoint_left.mp hC0_disj_B (hWC0 b' h) hb'B
      let L := (b' :: W) ++ Q
      have hLne : L ≠ [] := List.cons_ne_nil _ _
      have hLnd : L.Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_cons.mpr ⟨hb'notW, hWnd⟩, hQnd, fun a ha b hb heq => ?_⟩
        subst heq
        rcases List.mem_cons.mp ha with rfl | haW
        · exact hb'notQ hb
        · exact hQ_disj_C0 a hb (hWC0 a haW)
      have hLch : L.IsChain G.Adj := by
        have hb'W_ch : (b' :: W).IsChain G.Adj := by
          cases hWeq : W with
          | nil => exact (hWne hWeq).elim
          | cons w1 wt =>
            have hw1 : w1 = W.head hWne := by simp [hWeq]
            exact List.isChain_cons_cons.mpr ⟨hw1.symm ▸ hb'W, hWeq ▸ hWch⟩
        rw [List.isChain_append]
        refine ⟨hb'W_ch, hQch, fun a ha b hb => ?_⟩
        have hb'W_ne : b' :: W ≠ [] := List.cons_ne_nil _ _
        rw [Option.mem_def, List.getLast?_eq_some_getLast hb'W_ne, List.getLast_cons hWne] at ha
        rw [Option.mem_def, List.head?_eq_some_head hQne] at hb
        rw [← Option.some.inj ha, ← Option.some.inj hb]; exact hWhead
      refine hkill3 L hLne (by simp [L]; omega) hLnd hLch ?_ (by simp [L, hBS1 hb'B])
        (by rw [List.getLast_append_of_ne_nil _ hQne]; exact hQlastS2)
      intro z hz
      rcases List.mem_append.mp hz with hz1 | hz2
      · rcases List.mem_cons.mp hz1 with rfl | hzW
        · exact hS1D (hBS1 hb'B)
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hWC0 z hzW)).1).1
      · exact hQD z hz2
    have hdisjC0X : Disjoint C₀ X := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_union_left _ h2)
    have hdisjC0Y : Disjoint C₀ Y := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_union_right _ h2)
    -- Every element of `B` is in `X ∪ Y`, and no `x ∈ B ∩ X, y ∈ B ∩ Y` can be distinct (`hno_cross_B`).
    -- Since `2 ≤ B.card`, either `B ⊆ X` & `Disjoint B Y`, OR `B ⊆ Y` & `Disjoint B X`!
    by_cases hBX : ∃ x ∈ B, x ∈ X
    · obtain ⟨x₀, hx0B, hx0X⟩ := hBX
      have hdisjBY : Disjoint B Y := by
        refine Finset.disjoint_left.mpr fun y hyB hyY => ?_
        by_cases hxy : x₀ = y
        · -- Pick a second `b₂ ∈ B \ {x₀}` (`2 ≤ B.card`)!
          have hne : (B.erase x₀).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hx0B]; omega
          obtain ⟨b₂, hb₂⟩ := hne
          have hb2ne : b₂ ≠ x₀ := (Finset.mem_erase.mp hb₂).1
          have hb2B : b₂ ∈ B := Finset.mem_of_mem_erase hb₂
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hb2B).1 with hb2X | hb2Y
          · exact hno_cross_B b₂ hb2B hb2X y hyB hyY (hxy ▸ hb2ne)
          · exact hno_cross_B x₀ hx0B hx0X b₂ hb2B hb2Y hb2ne.symm
        · exact hno_cross_B x₀ hx0B hx0X y hyB hyY hxy
      have hBsubX : B ⊆ X := fun b hb => by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hb).1 with h | h
        · exact h
        · exact (Finset.disjoint_left.mp hdisjBY hb h).elim
      exact hone_side X Y (Finset.filter_subset _ _) (Finset.filter_subset _ _) ⟨p₂, hp2Y⟩
        hBsubX hdisjBY hdisjC0Y hno_path3
    · push Not at hBX
      have hdisjBX : Disjoint B X := Finset.disjoint_left.mpr fun x hxB hxX => hBX x hxB hxX
      have hBsubY : B ⊆ Y := fun b hb => by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hb).1 with h | h
        · exact (hBX b hb h).elim
        · exact h
      refine hone_side Y X (Finset.filter_subset _ _) (Finset.filter_subset _ _) ⟨p₁, hp1X⟩
        hBsubY hdisjBX hdisjC0X (fun Q hQ hQ3 hQnd hQch hQD hQh hQl => ?_)
      have hQrev_ne : Q.reverse ≠ [] := by simp [hQ]
      exact hno_path3 Q.reverse hQrev_ne (by simp; omega) (List.nodup_reverse.mpr hQnd)
        (cf_isChain_reverse hQch) (fun z hz => hQD z (List.mem_reverse.mp hz))
        (by rw [List.head_reverse]; exact hQl) (by rw [List.getLast_reverse]; exact hQh)

/-! #### Cases `L = 6`, `L = 7`, and `(4, 5)` Bipartite Supereulerian Lemma -/

/-- If `deg(u) ≥ 3` and every neighbor of `u` is one of `a, b, d`, then `u ~ d`. -/
private lemma cf_adj_third_of_deg3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a b d : V}
    (hdeg : 3 ≤ (Finset.univ.filter (G.Adj u)).card)
    (hsub : ∀ y : V, G.Adj u y → y = a ∨ y = b ∨ y = d) :
    G.Adj u d := by
  by_contra hnd
  have hs : Finset.univ.filter (G.Adj u) ⊆ {a, b} := by
    intro y hy
    rcases hsub y (Finset.mem_filter.mp hy).2 with rfl | rfl | rfl
    · simp
    · simp
    · exact (hnd (Finset.mem_filter.mp hy).2).elim
  have hle := le_trans (Finset.card_le_card hs) (Finset.card_le_two (a := a) (b := b))
  omega

/-- Every independent set of size `≥ 3` in `C₆` is `{0, 2, 4}` or `{1, 3, 5}`. -/
private lemma cf_fin6_indep3 (S : Finset (Fin 6)) (h3 : 3 ≤ S.card)
    (hind : ∀ i ∈ S, (i + 1) ∉ S) :
    S = {0, 2, 4} ∨ S = {1, 3, 5} := by
  have hpair_le : ∀ a b : Fin 6, b = a + 1 → (S ∩ {a, b}).card ≤ 1 := by
    intro a b hab
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hxS := (Finset.mem_inter.mp hx).1; have hyS := (Finset.mem_inter.mp hy).1
    have hxP := (Finset.mem_inter.mp hx).2; have hyP := (Finset.mem_inter.mp hy).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxP hyP
    rcases hxP with rfl | rfl <;> rcases hyP with rfl | rfl
    · rfl
    · exact (hind x hxS (hab ▸ hyS)).elim
    · exact (hind y hyS (hab ▸ hxS)).elim
    · rfl
  have hpart : S = (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5}) := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> tauto
  have h01 := hpair_le 0 1 rfl
  have h23 := hpair_le 2 3 rfl
  have h45 := hpair_le 4 5 rfl
  have hsum : S.card ≤ (S ∩ {0, 1}).card + (S ∩ {2, 3}).card + (S ∩ {4, 5}).card := by
    calc S.card = ((S ∩ {0, 1}) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5})).card := by rw [← hpart]
      _ ≤ ((S ∩ {0, 1}) ∪ (S ∩ {2, 3})).card + (S ∩ {4, 5}).card := Finset.card_union_le _ _
      _ ≤ (S ∩ {0, 1}).card + (S ∩ {2, 3}).card + (S ∩ {4, 5}).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hmem_pair : ∀ a b : Fin 6, 1 ≤ (S ∩ {a, b}).card → a ∈ S ∨ b ∈ S := by
    intro a b h1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h1
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl | h'
    · exact Or.inl (Finset.mem_inter.mp hx).1
    · exact Or.inr (Finset.mem_singleton.mp h' ▸ (Finset.mem_inter.mp hx).1)
  have hm01 := hmem_pair 0 1 (by omega)
  have hm23 := hmem_pair 2 3 (by omega)
  have hm45 := hmem_pair 4 5 (by omega)
  by_cases h0 : (0 : Fin 6) ∈ S
  · have h1 : (1 : Fin 6) ∉ S := hind 0 h0
    have h5 : (5 : Fin 6) ∉ S := fun h => hind 5 h (by simpa using h0)
    have h4 : (4 : Fin 6) ∈ S := hm45.resolve_right h5
    have h3' : (3 : Fin 6) ∉ S := fun h => hind 3 h h4
    have h2 : (2 : Fin 6) ∈ S := hm23.resolve_right h3'
    left; ext i; fin_cases i <;> simp [h0, h1, h2, h3', h4, h5]
  · have h1 : (1 : Fin 6) ∈ S := hm01.resolve_left h0
    have h2 : (2 : Fin 6) ∉ S := hind 1 h1
    have h3' : (3 : Fin 6) ∈ S := hm23.resolve_left h2
    have h4 : (4 : Fin 6) ∉ S := hind 3 h3'
    have h5 : (5 : Fin 6) ∈ S := hm45.resolve_left h4
    right; ext i; fin_cases i <;> simp [h0, h1, h2, h3', h4, h5]

/-- **Case `L = 6`**: impossible in a reduced triangle-free graph with `δ ≥ 3` and nonempty
independent complement `I`. -/
private lemma cf_no_longest_cycle_6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : ∀ u v w : V, ¬(G.Adj u v ∧ G.Adj v w ∧ G.Adj w u))
    (hmin3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hdegSum_le : ∀ H : Finset V, 2 ≤ H.card → ∑ v ∈ H, (H.filter (G.Adj v)).card ≤ 4 * H.card - 6)
    {C : List V} (hC : IsSimpleCycle G C)
    (hmax : ∀ C' : List V, IsSimpleCycle G C' → C'.length ≤ C.length)
    (hL6 : C.length = 6)
    (hI_ne : ∃ w : V, w ∉ C)
    (hI_ind : ∀ u v : V, u ∉ C → v ∉ C → ¬G.Adj u v) : False := by
  -- Helper assuming `w₀ ∉ C` sees `{C[0], C[2], C[4]}`!
  have hmain : ∀ (C' : List V) (hC' : IsSimpleCycle G C') (h6 : C'.length = 6)
      (hmax' : ∀ Z : List V, IsSimpleCycle G Z → Z.length ≤ 6)
      (hmem' : ∀ x, x ∈ C' ↔ x ∈ C) (w₀ : V), w₀ ∉ C' →
      G.Adj w₀ (C'[0]'(by omega)) → G.Adj w₀ (C'[2]'(by omega)) → G.Adj w₀ (C'[4]'(by omega)) → False := by
    intro C' hC' h6 hmax' hmem' w₀ hw0 hw0_0 hw0_2 hw0_4
    let c (i : Fin 6) : V := C'[i.1]'(by omega)
    have hc_inj : Function.Injective c := fun i j hij => by
      have h := (List.nodup_iff_injective_getElem.mp hC'.2.1)
        (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
      exact Fin.ext (by simpa using congrArg Fin.val h)
    have hc_adj : ∀ i : Fin 6, G.Adj (c i) (c (i + 1)) := fun i => by
      have hv := hC'.2.2 ⟨i.1, by omega⟩
      have hmod : (i.1 + 1) % C'.length = (i + 1).1 := by
        rw [h6]; fin_cases i <;> rfl
      simpa only [c, hmod] using hv
    have hc_mem : ∀ i : Fin 6, c i ∈ C' := fun i => List.getElem_mem _
    have hc_ne_w : ∀ (w : V), w ∉ C' → ∀ i : Fin 6, w ≠ c i := fun w hw i h => hw (h ▸ hc_mem i)
    -- Classify every `w ∉ C'`: its neighbors in `Fin 6` must be `{0, 2, 4}`!
    have hall_024 : ∀ w : V, w ∉ C' →
        (∀ i : Fin 6, G.Adj w (c i) ↔ i = 0 ∨ i = 2 ∨ i = 4) := by
      intro w hw
      let Sw : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 => G.Adj w (c i)
      have hSw_card : Sw.card = (Finset.univ.filter (G.Adj w)).card := by
        refine Finset.card_bij (fun i _ => c i) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i _ j _ heq; exact hc_inj heq
        · intro y hy
          have hwy : G.Adj w y := (Finset.mem_filter.mp hy).2
          have hyC' : y ∈ C' := by
            by_contra hynot
            exact hI_ind w y (fun h => hw ((hmem' w).mpr h)) (fun h => hynot ((hmem' y).mpr h)) hwy
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyC'
          exact ⟨⟨idx, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩, rfl⟩
      have hSw_ind : ∀ i ∈ Sw, (i + 1) ∉ Sw := fun i hi hi1 =>
        htri w (c i) (c (i + 1)) ⟨(Finset.mem_filter.mp hi).2, hc_adj i, (Finset.mem_filter.mp hi1).2.symm⟩
      rcases cf_fin6_indep3 Sw (by rw [hSw_card]; exact hmin3 w) hSw_ind with h024 | h135
      · intro i
        have := Finset.ext_iff.mp h024 i
        simpa [Sw] using this
      · exfalso
        have hw1 : G.Adj w (c 1) := (Finset.mem_filter.mp (h135 ▸ by decide : (1 : Fin 6) ∈ Sw)).2
        have hw3 : G.Adj w (c 3) := (Finset.mem_filter.mp (h135 ▸ by decide : (3 : Fin 6) ∈ Sw)).2
        have hw0_ne : w ≠ w₀ := fun h => by
          have : (0 : Fin 6) ∈ Sw := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hw0_0⟩
          rw [h135] at this; exact (by decide : (0 : Fin 6) ∉ ({1, 3, 5} : Finset (Fin 6))) this
        let Z : List V := [w₀, c 0, c 5, c 4, c 3, w, c 1, c 2]
        have hne_c : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j hij h => hij (hc_inj h)
        have hZnd : Z.Nodup := by
          simp [Z, hne_c, hc_ne_w w₀ hw0, hc_ne_w w hw, (hc_ne_w w hw _).symm, hw0_ne.symm]
        have hZch : Z.IsChain G.Adj := by
          simp only [Z, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hw0_0, (hc_adj 5).symm, (hc_adj 4).symm, (hc_adj 3).symm, hw3.symm, hw1, hc_adj 1⟩
        have hZcyc : IsSimpleCycle G Z := cf_isSimpleCycle_of_chain (by simp [Z]) hZnd hZch hw0_2.symm
        have := hmax' Z hZcyc
        simp [Z] at this
    -- Every odd vertex `c 1, c 3, c 5` has all neighbors inside `C'` and must have its diametral chord!
    have hodd_in_C : ∀ (k : Fin 6), (k = 1 ∨ k = 3 ∨ k = 5) → ∀ y : V, G.Adj (c k) y → ∃ j : Fin 6, y = c j := by
      intro k hk y hky
      by_cases hyC' : y ∈ C'
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyC'
        exact ⟨⟨idx, by omega⟩, rfl⟩
      · exfalso
        have := (hall_024 y hyC' k).mp hky.symm
        rcases hk with rfl | rfl | rfl <;> rcases this with h | h | h <;> cases h
    have hc14 : G.Adj (c 1) (c 4) := cf_adj_third_of_deg3 (hmin3 (c 1)) fun y hy => by
      obtain ⟨j, rfl⟩ := hodd_in_C 1 (Or.inl rfl) y hy
      fin_cases j
      · exact Or.inl rfl
      · exact (G.loopless.irrefl _ hy).elim
      · exact Or.inr (Or.inl rfl)
      · exact (htri (c 1) (c 2) (c 3) ⟨hc_adj 1, hc_adj 2, hy.symm⟩).elim
      · exact Or.inr (Or.inr rfl)
      · exact (htri (c 5) (c 0) (c 1) ⟨hc_adj 5, hc_adj 0, hy⟩).elim
    have hc30 : G.Adj (c 3) (c 0) := cf_adj_third_of_deg3 (hmin3 (c 3)) fun y hy => by
      obtain ⟨j, rfl⟩ := hodd_in_C 3 (Or.inr (Or.inl rfl)) y hy
      fin_cases j
      · exact Or.inr (Or.inr rfl)
      · exact (htri (c 1) (c 2) (c 3) ⟨hc_adj 1, hc_adj 2, hy⟩).elim
      · exact Or.inl rfl
      · exact (G.loopless.irrefl _ hy).elim
      · exact Or.inr (Or.inl rfl)
      · exact (htri (c 3) (c 4) (c 5) ⟨hc_adj 3, hc_adj 4, hy.symm⟩).elim
    have hc52 : G.Adj (c 5) (c 2) := cf_adj_third_of_deg3 (hmin3 (c 5)) fun y hy => by
      obtain ⟨j, rfl⟩ := hodd_in_C 5 (Or.inr (Or.inr rfl)) y hy
      fin_cases j
      · exact Or.inl rfl
      · exact (htri (c 5) (c 0) (c 1) ⟨hc_adj 5, hc_adj 0, hy.symm⟩).elim
      · exact Or.inr (Or.inr rfl)
      · exact (htri (c 3) (c 4) (c 5) ⟨hc_adj 3, hc_adj 4, hy⟩).elim
      · exact Or.inr (Or.inl rfl)
      · exact (G.loopless.irrefl _ hy).elim
    -- Sparsity contradiction on `H := {c 0, c 1, c 2, c 3, c 4, c 5, w₀}` (`|H| = 7`, degSum ≥ 24 > 22)!
    let H : Finset V := {c 0, c 1, c 2, c 3, c 4, c 5, w₀}
    have hHcard : H.card = 7 := by
      have hne_c : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j hij h => hij (hc_inj h)
      simp only [H]
      rw [Finset.card_insert_of_notMem (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
          Finset.card_insert_of_notMem (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
          Finset.card_insert_of_notMem (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
          Finset.card_insert_of_notMem (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
          Finset.card_insert_of_notMem (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
          Finset.card_pair (hc_ne_w w₀ hw0 5).symm]
    have hdeg_ge4 : ∀ u : V, G.Adj u (c 1) → G.Adj u (c 3) → G.Adj u (c 5) → G.Adj u w₀ →
        4 ≤ (H.filter (G.Adj u)).card := by
      intro u h1 h3 h5 hw
      have hsub : ({c 1, c 3, c 5, w₀} : Finset V) ⊆ H.filter (G.Adj u) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by simp [H], by assumption⟩
      have hcard4 : ({c 1, c 3, c 5, w₀} : Finset V).card = 4 := by
        have hne_c : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j hij h => hij (hc_inj h)
        rw [Finset.card_insert_of_notMem (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
            Finset.card_insert_of_notMem (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
            Finset.card_pair (hc_ne_w w₀ hw0 5).symm]
      have := Finset.card_le_card hsub; omega
    have hdeg_ge3 : ∀ u : V, G.Adj u (c 0) → G.Adj u (c 2) → G.Adj u (c 4) →
        3 ≤ (H.filter (G.Adj u)).card := by
      intro u h0 h2 h4
      have hsub : ({c 0, c 2, c 4} : Finset V) ⊆ H.filter (G.Adj u) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by simp [H], by assumption⟩
      have hcard3 : ({c 0, c 2, c 4} : Finset V).card = 3 := by
        have hne_c : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j hij h => hij (hc_inj h)
        rw [Finset.card_insert_of_notMem (by simp [hne_c]), Finset.card_pair (hne_c 2 4 (by decide))]
      have := Finset.card_le_card hsub; omega
    have hsum_ge24 : 24 ≤ ∑ v ∈ H, (H.filter (G.Adj v)).card := by
      have hne_c : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j hij h => hij (hc_inj h)
      have hH_sum : ∑ v ∈ H, (H.filter (G.Adj v)).card =
          ∑ v ∈ ({c 0, c 1, c 2, c 3, c 4, c 5, w₀} : Finset V), (H.filter (G.Adj v)).card := rfl
      rw [hH_sum,
          Finset.sum_insert (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
          Finset.sum_insert (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
          Finset.sum_insert (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
          Finset.sum_insert (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
          Finset.sum_insert (by simp [hne_c, (hc_ne_w w₀ hw0 _).symm]),
          Finset.sum_pair (hc_ne_w w₀ hw0 5).symm]
      have d0 := hdeg_ge4 (c 0) (hc_adj 0) hc30.symm (hc_adj 5).symm hw0_0.symm
      have d2 := hdeg_ge4 (c 2) (hc_adj 1).symm (hc_adj 2) hc52.symm hw0_2.symm
      have d4 := hdeg_ge4 (c 4) hc14.symm (hc_adj 3).symm (hc_adj 4) hw0_4.symm
      have d1 := hdeg_ge3 (c 1) (hc_adj 0).symm (hc_adj 1) hc14
      have d3 := hdeg_ge3 (c 3) hc30 (hc_adj 2).symm (hc_adj 3)
      have d5 := hdeg_ge3 (c 5) (hc_adj 5) hc52 (hc_adj 4).symm
      have dw := hdeg_ge3 w₀ hw0_0 hw0_2 hw0_4
      omega
    have hsp := hdegSum_le H (by omega)
    omega
  -- Pick `w₀ ∉ C` and classify its neighborhood in `C`, rotating by 1 if `{1, 3, 5}`!
  obtain ⟨w₀, hw0⟩ := hI_ne
  let c0 (i : Fin 6) : V := C[i.1]'(by omega)
  have hc0_inj : Function.Injective c0 := fun i j hij => by
    have h := (List.nodup_iff_injective_getElem.mp hC.2.1) (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  let Sw0 : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 => G.Adj w₀ (c0 i)
  have hSw0_card : Sw0.card = (Finset.univ.filter (G.Adj w₀)).card := by
    refine Finset.card_bij (fun i _ => c0 i) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ h; exact hc0_inj h
    · intro y hy
      have hwy : G.Adj w₀ y := (Finset.mem_filter.mp hy).2
      have hyC : y ∈ C := by by_contra h; exact hI_ind w₀ y hw0 h hwy
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyC
      exact ⟨⟨idx, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩, rfl⟩
  have hSw0_ind : ∀ i ∈ Sw0, (i + 1) ∉ Sw0 := fun i hi hi1 => by
    have hv := hC.2.2 ⟨i.1, by omega⟩
    have hmod : (i.1 + 1) % C.length = (i + 1).1 := by rw [hL6]; fin_cases i <;> rfl
    have hadj : G.Adj (c0 i) (c0 (i + 1)) := by simpa only [c0, hmod] using hv
    exact htri w₀ (c0 i) (c0 (i + 1)) ⟨(Finset.mem_filter.mp hi).2, hadj, (Finset.mem_filter.mp hi1).2.symm⟩
  rcases cf_fin6_indep3 Sw0 (by rw [hSw0_card]; exact hmin3 w₀) hSw0_ind with h024 | h135
  · exact hmain C hC hL6 (fun Z hZ => hL6 ▸ hmax Z hZ) (fun _ => Iff.rfl) w₀ hw0
      (Finset.mem_filter.mp (h024 ▸ by decide : (0 : Fin 6) ∈ Sw0)).2
      (Finset.mem_filter.mp (h024 ▸ by decide : (2 : Fin 6) ∈ Sw0)).2
      (Finset.mem_filter.mp (h024 ▸ by decide : (4 : Fin 6) ∈ Sw0)).2
  · let C1 := C.drop 1 ++ C.take 1
    have hC1_len : C1.length = 6 := by simp [C1, hL6]
    have hC1_mem : ∀ x, x ∈ C1 ↔ x ∈ C := fun x =>
      (List.perm_append_comm.trans (by rw [List.take_append_drop])).mem_iff
    have hC1_get : ∀ j : ℕ, (hj : j < 5) → C1[j]'(by omega) = C[j + 1]'(by omega) := fun j hj => by
      dsimp only [C1]; rw [List.getElem_append_left (by simp [hL6]; omega)]; simp
    refine hmain C1 (cf_cycle_rotate hC 1 (by omega)) hC1_len (fun Z hZ => hL6 ▸ hmax Z hZ) hC1_mem w₀
      (fun h => hw0 ((hC1_mem w₀).mp h)) ?_ ?_ ?_
    · rw [hC1_get 0 (by omega)]; exact (Finset.mem_filter.mp (h135 ▸ by decide : (1 : Fin 6) ∈ Sw0)).2
    · rw [hC1_get 2 (by omega)]; exact (Finset.mem_filter.mp (h135 ▸ by decide : (3 : Fin 6) ∈ Sw0)).2
    · rw [hC1_get 4 (by omega)]; exact (Finset.mem_filter.mp (h135 ▸ by decide : (5 : Fin 6) ∈ Sw0)).2

/-- Every independent set of size `≥ 3` in `C₇` is a rotation `{j, j+2, j+4}`. -/
private lemma cf_fin7_indep3 (S : Finset (Fin 7)) (h3 : 3 ≤ S.card)
    (hind : ∀ i ∈ S, (i + 1) ∉ S) :
    ∃ j : Fin 7, S = {j, j + 2, j + 4} := by
  have hpair_le : ∀ a b : Fin 7, b = a + 1 → (S ∩ {a, b}).card ≤ 1 := by
    intro a b hab
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hxS := (Finset.mem_inter.mp hx).1; have hyS := (Finset.mem_inter.mp hy).1
    have hxP := (Finset.mem_inter.mp hx).2; have hyP := (Finset.mem_inter.mp hy).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxP hyP
    rcases hxP with rfl | rfl <;> rcases hyP with rfl | rfl
    · rfl
    · exact (hind x hxS (hab ▸ hyS)).elim
    · exact (hind y hyS (hab ▸ hxS)).elim
    · rfl
  have hmem_pair : ∀ a b : Fin 7, 1 ≤ (S ∩ {a, b}).card → a ∈ S ∨ b ∈ S := by
    intro a b h1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h1
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl | h'
    · exact Or.inl (Finset.mem_inter.mp hx).1
    · exact Or.inr (Finset.mem_singleton.mp h' ▸ (Finset.mem_inter.mp hx).1)
  by_cases h0 : (0 : Fin 7) ∈ S
  · have h1 : (1 : Fin 7) ∉ S := hind 0 h0
    have h6 : (6 : Fin 7) ∉ S := fun h => hind 6 h (by simpa using h0)
    have hpart : S = {0} ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5}) := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      fin_cases i <;> simp [h0, h1, h6]
    have h23 := hpair_le 2 3 rfl
    have h45 := hpair_le 4 5 rfl
    have hsum : S.card ≤ 1 + (S ∩ {2, 3}).card + (S ∩ {4, 5}).card := by
      calc S.card = (({0} : Finset (Fin 7)) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5})).card := by rw [← hpart]
        _ ≤ (({0} : Finset (Fin 7)) ∪ (S ∩ {2, 3})).card + (S ∩ {4, 5}).card := Finset.card_union_le _ _
        _ ≤ ({0} : Finset (Fin 7)).card + (S ∩ {2, 3}).card + (S ∩ {4, 5}).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = 1 + (S ∩ {2, 3}).card + (S ∩ {4, 5}).card := by simp
    have hm23 := hmem_pair 2 3 (by omega)
    have hm45 := hmem_pair 4 5 (by omega)
    by_cases h2 : (2 : Fin 7) ∈ S
    · have h3' : (3 : Fin 7) ∉ S := hind 2 h2
      by_cases h4 : (4 : Fin 7) ∈ S
      · have h5 : (5 : Fin 7) ∉ S := hind 4 h4
        exact ⟨0, by ext i; fin_cases i <;> simp [h0, h1, h2, h3', h4, h5, h6]⟩
      · have h5 : (5 : Fin 7) ∈ S := hm45.resolve_left h4
        exact ⟨5, by ext i; fin_cases i <;> simp [h0, h1, h2, h3', h4, h5, h6]⟩
    · have h3' : (3 : Fin 7) ∈ S := hm23.resolve_left h2
      have h4 : (4 : Fin 7) ∉ S := hind 3 h3'
      have h5 : (5 : Fin 7) ∈ S := hm45.resolve_left h4
      exact ⟨3, by ext i; fin_cases i <;> simp [h0, h1, h2, h3', h4, h5, h6]⟩
  · have hpart : S = (S ∩ {1, 2}) ∪ (S ∩ {3, 4}) ∪ (S ∩ {5, 6}) := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      fin_cases i <;> simp [h0]
    have h12 := hpair_le 1 2 rfl
    have h34 := hpair_le 3 4 rfl
    have h56 := hpair_le 5 6 rfl
    have hsum : S.card ≤ (S ∩ {1, 2}).card + (S ∩ {3, 4}).card + (S ∩ {5, 6}).card := by
      calc S.card = ((S ∩ {1, 2}) ∪ (S ∩ {3, 4}) ∪ (S ∩ {5, 6})).card := by rw [← hpart]
        _ ≤ ((S ∩ {1, 2}) ∪ (S ∩ {3, 4})).card + (S ∩ {5, 6}).card := Finset.card_union_le _ _
        _ ≤ (S ∩ {1, 2}).card + (S ∩ {3, 4}).card + (S ∩ {5, 6}).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hm12 := hmem_pair 1 2 (by omega)
    have hm34 := hmem_pair 3 4 (by omega)
    have hm56 := hmem_pair 5 6 (by omega)
    by_cases h1 : (1 : Fin 7) ∈ S
    · have h2 : (2 : Fin 7) ∉ S := hind 1 h1
      by_cases h3' : (3 : Fin 7) ∈ S
      · have h4 : (4 : Fin 7) ∉ S := hind 3 h3'
        by_cases h5 : (5 : Fin 7) ∈ S
        · have h6 : (6 : Fin 7) ∉ S := hind 5 h5
          exact ⟨1, by ext i; fin_cases i <;> simp [h0, h1, h2, h3', h4, h5, h6]⟩
        · have h6 : (6 : Fin 7) ∈ S := hm56.resolve_left h5
          exact ⟨6, by ext i; fin_cases i <;> simp [h0, h1, h2, h3', h4, h5, h6]⟩
      · have h4 : (4 : Fin 7) ∈ S := hm34.resolve_left h3'
        have h5 : (5 : Fin 7) ∉ S := hind 4 h4
        have h6 : (6 : Fin 7) ∈ S := hm56.resolve_left h5
        exact ⟨4, by ext i; fin_cases i <;> simp [h0, h1, h2, h3', h4, h5, h6]⟩
    · have h2 : (2 : Fin 7) ∈ S := hm12.resolve_left h1
      have h3' : (3 : Fin 7) ∉ S := hind 2 h2
      have h4 : (4 : Fin 7) ∈ S := hm34.resolve_left h3'
      have h5 : (5 : Fin 7) ∉ S := hind 4 h4
      have h6 : (6 : Fin 7) ∈ S := hm56.resolve_left h5
      exact ⟨2, by ext i; fin_cases i <;> simp [h0, h1, h2, h3', h4, h5, h6]⟩

/-- **Case `L = 7`**: impossible in a triangle-free graph with `δ ≥ 3` and nonempty independent
complement `I`. -/
private lemma cf_no_longest_cycle_7 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : ∀ u v w : V, ¬(G.Adj u v ∧ G.Adj v w ∧ G.Adj w u))
    (hmin3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    {C : List V} (hC : IsSimpleCycle G C)
    (hmax : ∀ C' : List V, IsSimpleCycle G C' → C'.length ≤ C.length)
    (hL7 : C.length = 7)
    (hI_ne : ∃ w : V, w ∉ C)
    (hI_ind : ∀ u v : V, u ∉ C → v ∉ C → ¬G.Adj u v) : False := by
  -- Pick `w₀ ∉ C`, classify its neighborhood `{j₀, j₀+2, j₀+4}`, and rotate `C` by `j₀`!
  obtain ⟨w₀, hw0⟩ := hI_ne
  let Sw_of (C' : List V) (h7 : C'.length = 7) (w : V) : Finset (Fin 7) :=
    Finset.univ.filter fun i : Fin 7 => G.Adj w (C'[i.1]'(by omega))
  have hclass : ∀ (C' : List V) (hC' : IsSimpleCycle G C') (h7 : C'.length = 7)
      (hmem' : ∀ x, x ∈ C' ↔ x ∈ C) (w : V), w ∉ C' →
      ∃ j : Fin 7, Sw_of C' h7 w = {j, j + 2, j + 4} := by
    intro C' hC' h7 hmem' w hw
    have hc_inj : Function.Injective (fun i : Fin 7 => C'[i.1]'(by omega)) := fun i j hij => by
      have h := (List.nodup_iff_injective_getElem.mp hC'.2.1) (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
      exact Fin.ext (by simpa using congrArg Fin.val h)
    have hcard : (Sw_of C' h7 w).card = (Finset.univ.filter (G.Adj w)).card := by
      refine Finset.card_bij (fun i _ => C'[i.1]'(by omega)) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i _ j _ h; exact hc_inj h
      · intro y hy
        have hwy : G.Adj w y := (Finset.mem_filter.mp hy).2
        have hyC' : y ∈ C' := by
          by_contra h; exact hI_ind w y (fun hm => hw ((hmem' w).mpr hm)) (fun hm => h ((hmem' y).mpr hm)) hwy
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyC'
        exact ⟨⟨idx, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩, rfl⟩
    have hind : ∀ i ∈ Sw_of C' h7 w, (i + 1) ∉ Sw_of C' h7 w := fun i hi hi1 => by
      have hv := hC'.2.2 ⟨i.1, by omega⟩
      have hmod : (i.1 + 1) % C'.length = (i + 1).1 := by rw [h7]; fin_cases i <;> rfl
      have hadj : G.Adj (C'[i.1]'(by omega)) (C'[(i + 1).1]'(by omega)) := by simpa only [hmod] using hv
      exact htri w _ _ ⟨(Finset.mem_filter.mp hi).2, hadj, (Finset.mem_filter.mp hi1).2.symm⟩
    exact cf_fin7_indep3 _ (by rw [hcard]; exact hmin3 w) hind
  obtain ⟨j₀, hj0⟩ := hclass C hC hL7 (fun _ => Iff.rfl) w₀ hw0
  let C' := C.drop j₀.1 ++ C.take j₀.1
  have hC' : IsSimpleCycle G C' := cf_cycle_rotate hC j₀.1 (by omega)
  have hC'7 : C'.length = 7 := by simp [C', hL7]
  have hC'mem : ∀ x, x ∈ C' ↔ x ∈ C := fun x =>
    (List.perm_append_comm.trans (by rw [List.take_append_drop])).mem_iff
  have hw0' : w₀ ∉ C' := fun h => hw0 ((hC'mem w₀).mp h)
  let c (i : Fin 7) : V := C'[i.1]'(by omega)
  have hc_get : ∀ i : Fin 7, c i = C[(i + j₀).1]'(by omega) := fun i => by
    dsimp only [c, C']
    by_cases hlt : i.1 < 7 - j₀.1
    · rw [List.getElem_append_left (by simp [hL7]; omega)]
      simp only [List.getElem_drop]; congr 1
      have : (i + j₀).1 = (i.1 + j₀.1) % 7 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [List.getElem_append_right (by simp [hL7]; omega)]
      simp only [List.length_drop, List.getElem_take, hL7]; congr 1
      have : (i + j₀).1 = (i.1 + j₀.1) % 7 := rfl
      rw [this, show i.1 + j₀.1 = (i.1 - (7 - j₀.1)) + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hw0_0 : G.Adj w₀ (c 0) := by
    have hm : G.Adj w₀ C[j₀.1] := (Finset.mem_filter.mp (hj0 ▸ by simp : j₀ ∈ Sw_of C hL7 w₀)).2
    have heq : c 0 = C[j₀.1] := (hc_get 0).trans (by congr 1; simp)
    exact heq.symm ▸ hm
  have hw0_2 : G.Adj w₀ (c 2) := by
    have hm : G.Adj w₀ C[(j₀ + 2).1] := (Finset.mem_filter.mp (hj0 ▸ by simp : j₀ + 2 ∈ Sw_of C hL7 w₀)).2
    have heq : c 2 = C[(j₀ + 2).1] := (hc_get 2).trans (by congr 1; rw [add_comm])
    exact heq.symm ▸ hm
  have hw0_4 : G.Adj w₀ (c 4) := by
    have hm : G.Adj w₀ C[(j₀ + 4).1] := (Finset.mem_filter.mp (hj0 ▸ by simp : j₀ + 4 ∈ Sw_of C hL7 w₀)).2
    have heq : c 4 = C[(j₀ + 4).1] := (hc_get 4).trans (by congr 1; rw [add_comm])
    exact heq.symm ▸ hm
  have hc_inj : Function.Injective c := fun i j hij => by
    have h := (List.nodup_iff_injective_getElem.mp hC'.2.1) (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hc_adj : ∀ i : Fin 7, G.Adj (c i) (c (i + 1)) := fun i => by
    have hv := hC'.2.2 ⟨i.1, by omega⟩
    have hmod : (i.1 + 1) % C'.length = (i + 1).1 := by rw [hC'7]; fin_cases i <;> rfl
    simpa only [c, hmod] using hv
  have hc_ne_w : ∀ (w : V), w ∉ C' → ∀ i : Fin 7, w ≠ c i := fun w hw i h => hw (h ▸ List.getElem_mem _)
  -- Helper: prove a cycle of length 8 or 9 (using `w₀`, `w₁`, and distinct `c i`s) contradicts `hmax`!
  have hkill_cyc : ∀ (Z : List V) (hZ8 : 8 ≤ Z.length), Z.Nodup → Z.IsChain G.Adj →
      G.Adj (Z.getLast (fun h => by simp [h] at hZ8)) (Z.head (fun h => by simp [h] at hZ8)) → False := by
    intro Z hZ8 hZnd hZch hZcl
    have := hmax Z (cf_isSimpleCycle_of_chain (by omega) hZnd hZch hZcl)
    omega
  -- Helper for proving `Nodup` of lists built from `{w₀, w₁}` and `c i`s!
  have hne_c : ∀ i j : Fin 7, i ≠ j → c i ≠ c j := fun i j hij h => hij (hc_inj h)
  -- Show EVERY `w ∉ C'` has `Sw_of C' hC'7 w = {0, 2, 4}`!
  have hall_024 : ∀ w : V, w ∉ C' → Sw_of C' hC'7 w = {0, 2, 4} := by
    intro w hw
    obtain ⟨j, hj⟩ := hclass C' hC' hC'7 hC'mem w hw
    by_cases hj0' : j = 0
    · simpa [hj0'] using hj
    · exfalso
      have hmem_w : ∀ i : Fin 7, i ∈ ({j, j + 2, j + 4} : Finset (Fin 7)) → G.Adj w (c i) := fun i hi => by
        have hm : i ∈ Sw_of C' hC'7 w := hj ▸ hi
        exact (Finset.mem_filter.mp hm).2
      have hne_ww0 : w ≠ w₀ := by
        intro hEq; subst hEq
        have h0in : (0 : Fin 7) ∈ ({j, j + 2, j + 4} : Finset (Fin 7)) := hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_0⟩
        have h2in : (2 : Fin 7) ∈ ({j, j + 2, j + 4} : Finset (Fin 7)) := hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_2⟩
        have h4in : (4 : Fin 7) ∈ ({j, j + 2, j + 4} : Finset (Fin 7)) := hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_4⟩
        fin_cases j
        · exact hj0' rfl
        all_goals simp at h0in h2in h4in
      have hww0 : w₀ ≠ w := hne_ww0.symm
      fin_cases j
      · exact hj0' rfl
      · -- `j = 1` (`{1, 3, 5}`): `C₉ = [w₀, c 2, c 1, w, c 3, c 4, c 5, c 6, c 0]`
        have h1 := hmem_w 1 (by decide); have h3 := hmem_w 3 (by decide)
        refine hkill_cyc [w₀, c 2, c 1, w, c 3, c 4, c 5, c 6, c 0] (by simp) ?_ ?_ hw0_0.symm
        · simp [hne_c, hc_ne_w w₀ hw0', hc_ne_w w hw, (hc_ne_w w hw _).symm, hww0]
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hw0_2, (hc_adj 1).symm, h1.symm, h3, hc_adj 3, hc_adj 4, hc_adj 5, hc_adj 6⟩
      · -- `j = 2` (`{2, 4, 6}`): `C₈ = [w₀, c 0, c 1, c 2, w, c 6, c 5, c 4]`
        have h2 := hmem_w 2 (by decide); have h6 := hmem_w 6 (by decide)
        refine hkill_cyc [w₀, c 0, c 1, c 2, w, c 6, c 5, c 4] (by simp) ?_ ?_ hw0_4.symm
        · simp [hne_c, hc_ne_w w₀ hw0', hc_ne_w w hw, (hc_ne_w w hw _).symm, hww0]
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hw0_0, hc_adj 0, hc_adj 1, h2.symm, h6, (hc_adj 5).symm, (hc_adj 4).symm⟩
      · -- `j = 3` (`{3, 5, 0}`): `C₈ = [w₀, c 4, c 5, w, c 3, c 2, c 1, c 0]`
        have h3 := hmem_w 3 (by decide); have h5 := hmem_w 5 (by decide)
        refine hkill_cyc [w₀, c 4, c 5, w, c 3, c 2, c 1, c 0] (by simp) ?_ ?_ hw0_0.symm
        · simp [hne_c, hc_ne_w w₀ hw0', hc_ne_w w hw, (hc_ne_w w hw _).symm, hww0]
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hw0_4, hc_adj 4, h5.symm, h3, (hc_adj 2).symm, (hc_adj 1).symm, (hc_adj 0).symm⟩
      · -- `j = 4` (`{4, 6, 1}`): `C₈ = [w₀, c 0, c 6, w, c 1, c 2, c 3, c 4]`
        have h6 := hmem_w 6 (by decide); have h1 := hmem_w 1 (by decide)
        refine hkill_cyc [w₀, c 0, c 6, w, c 1, c 2, c 3, c 4] (by simp) ?_ ?_ hw0_4.symm
        · simp [hne_c, hc_ne_w w₀ hw0', hc_ne_w w hw, (hc_ne_w w hw _).symm, hww0]
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hw0_0, (hc_adj 6).symm, h6.symm, h1, hc_adj 1, hc_adj 2, hc_adj 3⟩
      · -- `j = 5` (`{5, 0, 2}`): `C₈ = [w₀, c 4, c 3, c 2, w, c 5, c 6, c 0]`
        have h2 := hmem_w 2 (by decide); have h5 := hmem_w 5 (by decide)
        refine hkill_cyc [w₀, c 4, c 3, c 2, w, c 5, c 6, c 0] (by simp) ?_ ?_ hw0_0.symm
        · simp [hne_c, hc_ne_w w₀ hw0', hc_ne_w w hw, (hc_ne_w w hw _).symm, hww0]
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hw0_4, (hc_adj 3).symm, (hc_adj 2).symm, h2.symm, h5, hc_adj 5, hc_adj 6⟩
      · -- `j = 6` (`{6, 1, 3}`): `C₉ = [w₀, c 2, c 3, w, c 1, c 0, c 6, c 5, c 4]`
        have h3 := hmem_w 3 (by decide); have h1 := hmem_w 1 (by decide)
        refine hkill_cyc [w₀, c 2, c 3, w, c 1, c 0, c 6, c 5, c 4] (by simp) ?_ ?_ hw0_4.symm
        · simp [hne_c, hc_ne_w w₀ hw0', hc_ne_w w hw, (hc_ne_w w hw _).symm, hww0]
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hw0_2, hc_adj 2, h3.symm, h1, (hc_adj 0).symm, (hc_adj 6).symm, (hc_adj 5).symm, (hc_adj 4).symm⟩
  -- Neither `c 5` nor `c 6` sees any vertex outside `C'`!
  have h56_in : ∀ (k : Fin 7), (k = 5 ∨ k = 6) → ∀ y : V, G.Adj (c k) y → ∃ j : Fin 7, y = c j := by
    intro k hk y hky
    by_cases hyC' : y ∈ C'
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyC'; exact ⟨⟨idx, by omega⟩, rfl⟩
    · exfalso
      have hmem : k ∈ Sw_of C' hC'7 y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hky.symm⟩
      rw [hall_024 y hyC'] at hmem
      rcases hk with rfl | rfl <;> exact (by decide : _ ∉ ({0, 2, 4} : Finset (Fin 7))) hmem
  -- Kill `c 1 ~ c 5` and `c 3 ~ c 6` via explicit `C₈`s!
  have hn15 : ¬G.Adj (c 5) (c 1) := fun h51 => by
    refine hkill_cyc [w₀, c 0, c 6, c 5, c 1, c 2, c 3, c 4] (by simp) ?_ ?_ hw0_4.symm
    · simp [hne_c, hc_ne_w w₀ hw0']
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hw0_0, (hc_adj 6).symm, (hc_adj 5).symm, h51, hc_adj 1, hc_adj 2, hc_adj 3⟩
  have hn36 : ¬G.Adj (c 6) (c 3) := fun h63 => by
    refine hkill_cyc [w₀, c 4, c 5, c 6, c 3, c 2, c 1, c 0] (by simp) ?_ ?_ hw0_0.symm
    · simp [hne_c, hc_ne_w w₀ hw0']
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hw0_4, hc_adj 4, hc_adj 5, h63, (hc_adj 2).symm, (hc_adj 1).symm, (hc_adj 0).symm⟩
  -- Both `c 5` and `c 6` are forced to see `c 2`, creating triangle `c 2 - c 5 - c 6`!
  have hc52 : G.Adj (c 5) (c 2) := cf_adj_third_of_deg3 (hmin3 (c 5)) fun y hy => by
    obtain ⟨j, rfl⟩ := h56_in 5 (Or.inl rfl) y hy
    fin_cases j
    · exact (htri (c 5) (c 6) (c 0) ⟨hc_adj 5, hc_adj 6, hy.symm⟩).elim
    · exact (hn15 hy).elim
    · exact Or.inr (Or.inr rfl)
    · exact (htri (c 3) (c 4) (c 5) ⟨hc_adj 3, hc_adj 4, hy⟩).elim
    · exact Or.inl rfl
    · exact (G.loopless.irrefl _ hy).elim
    · exact Or.inr (Or.inl rfl)
  have hc62 : G.Adj (c 6) (c 2) := cf_adj_third_of_deg3 (hmin3 (c 6)) fun y hy => by
    obtain ⟨j, rfl⟩ := h56_in 6 (Or.inr rfl) y hy
    fin_cases j
    · exact Or.inl rfl
    · exact (htri (c 6) (c 0) (c 1) ⟨hc_adj 6, hc_adj 0, hy.symm⟩).elim
    · exact Or.inr (Or.inr rfl)
    · exact (hn36 hy).elim
    · exact (htri (c 4) (c 5) (c 6) ⟨hc_adj 4, hc_adj 5, hy⟩).elim
    · exact Or.inr (Or.inl rfl)
    · exact (G.loopless.irrefl _ hy).elim
  exact htri (c 2) (c 5) (c 6) ⟨hc52.symm, hc_adj 5, hc62⟩

/-- **`(4, 5)` Bipartite Supereulerian Lemma**: every simple multigraph whose vertices partition
into `A` (`|A| = 4`) and `B` (`|B| = 5`) with every `b ∈ B` having exactly `3` neighbors in `A`
and every `a ∈ A` having at least `3` neighbors in `B` is supereulerian (via a 10-edge `C₄ ∪ C₆`
spanning Eulerian subgraph!). -/
private lemma cf_bipartite_4_5_supereulerian {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) [DecidableRel (M.toSimpleGraph Finset.univ).Adj]
    (A B : Finset V) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hA4 : A.card = 4) (hB5 : B.card = 5)
    (hB3 : ∀ b ∈ B, (A.filter ((M.toSimpleGraph Finset.univ).Adj b)).card = 3)
    (hA3 : ∀ a ∈ A, 3 ≤ (B.filter ((M.toSimpleGraph Finset.univ).Adj a)).card) :
    M.Supereulerian := by
  classical
  let G := M.toSimpleGraph Finset.univ
  -- Unified 10-edge `C₄ ∪ C₆` spanning Eulerian subgraph builder!
  have hbuild10 : ∀ (u₀ p₁ p₂ q₁ : V) (v₀ v₁ v₂ v₃ v₄ : V),
      u₀ ∈ A → p₁ ∈ A → p₂ ∈ A → q₁ ∈ A →
      u₀ ≠ p₁ → u₀ ≠ p₂ → u₀ ≠ q₁ → p₁ ≠ p₂ → p₁ ≠ q₁ → p₂ ≠ q₁ →
      v₀ ∈ B → v₁ ∈ B → v₂ ∈ B → v₃ ∈ B → v₄ ∈ B →
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₀ ≠ v₄ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₁ ≠ v₄ →
      v₂ ≠ v₃ → v₂ ≠ v₄ → v₃ ≠ v₄ →
      G.Adj p₁ v₀ → G.Adj p₂ v₀ → G.Adj p₂ v₁ → G.Adj p₁ v₁ →
      G.Adj u₀ v₂ → G.Adj q₁ v₂ → G.Adj q₁ v₃ → G.Adj p₁ v₃ → G.Adj p₁ v₄ → G.Adj u₀ v₄ →
      M.Supereulerian := by
    intro u₀ p₁ p₂ q₁ v₀ v₁ v₂ v₃ v₄ hu0A hp1A hp2A hq1A hu0p1 hu0p2 hu0q1 hp1p2 hp1q1 hp2q1
      hv0B hv1B hv2B hv3B hv4B h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9
    have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
    have hA_eq : A = {u₀, p₁, p₂, q₁} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hnot
        have hsub : ({u₀, p₁, p₂, q₁} : Finset V) ⊆ A := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> assumption
        have hsub' : insert x ({u₀, p₁, p₂, q₁} : Finset V) ⊆ A := Finset.insert_subset_iff.mpr ⟨hx, hsub⟩
        have h4 : ({u₀, p₁, p₂, q₁} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hu0p1, hu0p2, hu0q1]),
              Finset.card_insert_of_notMem (by simp [hp1p2, hp1q1]), Finset.card_pair hp2q1]
        have := Finset.card_le_card hsub'
        rw [Finset.card_insert_of_notMem hnot, h4] at this; omega
      · rw [Finset.card_insert_of_notMem (by simp [hu0p1, hu0p2, hu0q1]),
            Finset.card_insert_of_notMem (by simp [hp1p2, hp1q1]), Finset.card_pair hp2q1]; omega
    have hB_eq : B = {v₀, v₁, v₂, v₃, v₄} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hnot
        have hsub : ({v₀, v₁, v₂, v₃, v₄} : Finset V) ⊆ B := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hsub' : insert x ({v₀, v₁, v₂, v₃, v₄} : Finset V) ⊆ B := Finset.insert_subset_iff.mpr ⟨hx, hsub⟩
        have h5 : ({v₀, v₁, v₂, v₃, v₄} : Finset V).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04]),
              Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
              Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
        have := Finset.card_le_card hsub'
        rw [Finset.card_insert_of_notMem hnot, h5] at this; omega
      · rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04]),
            Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
            Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]; omega
    let pairs : Fin 10 → V × V := fun k => match k.1 with
      | 0 => (p₁, v₀) | 1 => (p₂, v₀) | 2 => (p₂, v₁) | 3 => (p₁, v₁) | 4 => (u₀, v₂)
      | 5 => (q₁, v₂) | 6 => (q₁, v₃) | 7 => (p₁, v₃) | 8 => (p₁, v₄) | _ => (u₀, v₄)
    have hpairs_adj : ∀ k : Fin 10, G.Adj (pairs k).1 (pairs k).2 := by
      intro k; fin_cases k <;> dsimp [pairs] <;> assumption
    have hpairs_in : ∀ k : Fin 10, (pairs k).1 ∈ A ∧ (pairs k).2 ∈ B := by
      intro k; fin_cases k <;> dsimp [pairs] <;> exact ⟨‹_›, ‹_›⟩
    let edge (k : Fin 10) : E := (hpairs_adj k).choose
    have hedge_ends : ∀ k : Fin 10,
        (M.end₁ (edge k) = (pairs k).1 ∧ M.end₂ (edge k) = (pairs k).2) ∨
        (M.end₁ (edge k) = (pairs k).2 ∧ M.end₂ (edge k) = (pairs k).1) :=
      fun k => (hpairs_adj k).choose_spec.2
    have hedge_inj : Function.Injective edge := by
      intro i j hij
      have h1 := hedge_ends i
      have h2 := hij ▸ hedge_ends j
      have hpair_eq : pairs i = pairs j := by
        have hiA := (hpairs_in i).1; have hiB := (hpairs_in i).2
        have hjA := (hpairs_in j).1; have hjB := (hpairs_in j).2
        rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact Prod.ext (a1.symm.trans b1) (a2.symm.trans b2)
        · exact (hAB_ne _ hiA _ hjB (a1.symm.trans b1)).elim
        · exact (hAB_ne _ hjA _ hiB (b1.symm.trans a1)).elim
        · exact Prod.ext (a2.symm.trans b2) (a1.symm.trans b1)
      fin_cases i <;> fin_cases j <;> dsimp [pairs] at hpair_eq <;>
        first
        | rfl
        | (have h1 := congrArg Prod.fst hpair_eq; have h2 := congrArg Prod.snd hpair_eq;
           first | exact (hu0p1 h1).elim | exact (hu0p1 h1.symm).elim
                 | exact (hu0p2 h1).elim | exact (hu0p2 h1.symm).elim
                 | exact (hu0q1 h1).elim | exact (hu0q1 h1.symm).elim
                 | exact (hp1p2 h1).elim | exact (hp1p2 h1.symm).elim
                 | exact (hp1q1 h1).elim | exact (hp1q1 h1.symm).elim
                 | exact (hp2q1 h1).elim | exact (hp2q1 h1.symm).elim
                 | exact (h01 h2).elim | exact (h01 h2.symm).elim
                 | exact (h03 h2).elim | exact (h03 h2.symm).elim
                 | exact (h04 h2).elim | exact (h04 h2.symm).elim
                 | exact (h13 h2).elim | exact (h13 h2.symm).elim
                 | exact (h14 h2).elim | exact (h14 h2.symm).elim
                 | exact (h23 h2).elim | exact (h23 h2.symm).elim
                 | exact (h24 h2).elim | exact (h24 h2.symm).elim
                 | exact (h34 h2).elim | exact (h34 h2.symm).elim)
    let S : Finset E := Finset.univ.image edge
    have hadjS : ∀ k : Fin 10, (M.toSimpleGraph S).Adj (pairs k).1 (pairs k).2 := fun k =>
      ⟨edge k, Finset.mem_image_of_mem edge (Finset.mem_univ k), hedge_ends k⟩
    have hreach_p1 : ∀ x : V, (M.toSimpleGraph S).Reachable p₁ x := by
      have r_v0 : (M.toSimpleGraph S).Reachable p₁ v₀ := (hadjS 0).reachable
      have r_p2 : (M.toSimpleGraph S).Reachable p₁ p₂ := r_v0.trans (hadjS 1).symm.reachable
      have r_v1 : (M.toSimpleGraph S).Reachable p₁ v₁ := (hadjS 3).reachable
      have r_v3 : (M.toSimpleGraph S).Reachable p₁ v₃ := (hadjS 7).reachable
      have r_q1 : (M.toSimpleGraph S).Reachable p₁ q₁ := r_v3.trans (hadjS 6).symm.reachable
      have r_v2 : (M.toSimpleGraph S).Reachable p₁ v₂ := r_q1.trans (hadjS 5).reachable
      have r_v4 : (M.toSimpleGraph S).Reachable p₁ v₄ := (hadjS 8).reachable
      have r_u0 : (M.toSimpleGraph S).Reachable p₁ u₀ := r_v4.trans (hadjS 9).symm.reachable
      intro x
      have hxAB : x ∈ A ∪ B := hcov.symm ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · rw [hA_eq] at hxA; simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
        rcases hxA with rfl | rfl | rfl | rfl
        · exact r_u0
        · exact SimpleGraph.Reachable.refl _
        · exact r_p2
        · exact r_q1
      · rw [hB_eq] at hxB; simp only [Finset.mem_insert, Finset.mem_singleton] at hxB
        rcases hxB with rfl | rfl | rfl | rfl | rfl
        · exact r_v0
        · exact r_v1
        · exact r_v2
        · exact r_v3
        · exact r_v4
    have hdegS : ∀ x : V, M.degIn S x =
        (Finset.univ.filter fun k : Fin 10 => (pairs k).1 = x ∨ (pairs k).2 = x).card := by
      intro x
      unfold MGraph.degIn
      rw [show S = Finset.univ.image edge from rfl, Finset.filter_image, Finset.card_image_of_injective _ hedge_inj]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hedge_ends k with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [a1, a2, or_comm]
    have hfin10_even : ∀ (x : V) (T : Finset (Fin 10)),
        (∀ k : Fin 10, ((pairs k).1 = x ∨ (pairs k).2 = x) ↔ k ∈ T) → Even T.card → Even (M.degIn S x) := by
      intro x T hiff hev
      rw [hdegS x]
      have hEq : (Finset.univ.filter fun k : Fin 10 => (pairs k).1 = x ∨ (pairs k).2 = x) = T := by
        ext k; simpa using hiff k
      rwa [hEq]
    have hA_iff : ∀ (x : V), x ∈ A → ∀ (T : Finset (Fin 10)),
        (∀ k : Fin 10, (pairs k).1 = x ↔ k ∈ T) → Even T.card → Even (M.degIn S x) := by
      intro x hx T hiff hev
      exact hfin10_even x T (fun k => ⟨fun h => (hiff k).mp (h.resolve_right
        (hAB_ne x hx (pairs k).2 (hpairs_in k).2).symm), fun h => Or.inl ((hiff k).mpr h)⟩) hev
    have hB_iff : ∀ (x : V), x ∈ B → ∀ (T : Finset (Fin 10)),
        (∀ k : Fin 10, (pairs k).2 = x ↔ k ∈ T) → Even T.card → Even (M.degIn S x) := by
      intro x hx T hiff hev
      exact hfin10_even x T (fun k => ⟨fun h => (hiff k).mp (h.resolve_left
        (hAB_ne (pairs k).1 (hpairs_in k).1 x hx)), fun h => Or.inr ((hiff k).mpr h)⟩) hev
    have : Nonempty V := ⟨p₁⟩
    refine ⟨S, ⟨fun x y => (hreach_p1 x).symm.trans (hreach_p1 y)⟩, fun x => ?_⟩
    have hxAB : x ∈ A ∪ B := hcov.symm ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · rw [hA_eq] at hxA; simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with hx | hx | hx | hx <;> rw [hx]
      · exact hA_iff u₀ hu0A {4, 9} (fun k => by
          fin_cases k <;> dsimp [pairs] <;>
            first
            | exact ⟨fun _ => by decide, fun _ => rfl⟩
            | exact ⟨fun h => by first | exact (hu0p1 h.symm).elim | exact (hu0p2 h.symm).elim | exact (hu0q1 h.symm).elim,
                     fun h => by exfalso; revert h; decide⟩) (by decide)
      · exact hA_iff p₁ hp1A {0, 3, 7, 8} (fun k => by
          fin_cases k <;> dsimp [pairs] <;>
            first
            | exact ⟨fun _ => by decide, fun _ => rfl⟩
            | exact ⟨fun h => by first | exact (hu0p1 h).elim | exact (hp1p2 h.symm).elim | exact (hp1q1 h.symm).elim,
                     fun h => by exfalso; revert h; decide⟩) (by decide)
      · exact hA_iff p₂ hp2A {1, 2} (fun k => by
          fin_cases k <;> dsimp [pairs] <;>
            first
            | exact ⟨fun _ => by decide, fun _ => rfl⟩
            | exact ⟨fun h => by first | exact (hu0p2 h).elim | exact (hp1p2 h).elim | exact (hp2q1 h.symm).elim,
                     fun h => by exfalso; revert h; decide⟩) (by decide)
      · exact hA_iff q₁ hq1A {5, 6} (fun k => by
          fin_cases k <;> dsimp [pairs] <;>
            first
            | exact ⟨fun _ => by decide, fun _ => rfl⟩
            | exact ⟨fun h => by first | exact (hu0q1 h).elim | exact (hp1q1 h).elim | exact (hp2q1 h).elim,
                     fun h => by exfalso; revert h; decide⟩) (by decide)
    · rw [hB_eq] at hxB; simp only [Finset.mem_insert, Finset.mem_singleton] at hxB
      rcases hxB with hx | hx | hx | hx | hx <;> rw [hx]
      · exact hB_iff v₀ hv0B {0, 1} (fun k => by
          fin_cases k <;> dsimp [pairs] <;>
            first
            | exact ⟨fun _ => by decide, fun _ => rfl⟩
            | exact ⟨fun h => by first | exact (h01 h.symm).elim | exact (h02 h.symm).elim | exact (h03 h.symm).elim | exact (h04 h.symm).elim,
                     fun h => by exfalso; revert h; decide⟩) (by decide)
      · exact hB_iff v₁ hv1B {2, 3} (fun k => by
          fin_cases k <;> dsimp [pairs] <;>
            first
            | exact ⟨fun _ => by decide, fun _ => rfl⟩
            | exact ⟨fun h => by first | exact (h01 h).elim | exact (h12 h.symm).elim | exact (h13 h.symm).elim | exact (h14 h.symm).elim,
                     fun h => by exfalso; revert h; decide⟩) (by decide)
      · exact hB_iff v₂ hv2B {4, 5} (fun k => by
          fin_cases k <;> dsimp [pairs] <;>
            first
            | exact ⟨fun _ => by decide, fun _ => rfl⟩
            | exact ⟨fun h => by first | exact (h02 h).elim | exact (h12 h).elim | exact (h23 h.symm).elim | exact (h24 h.symm).elim,
                     fun h => by exfalso; revert h; decide⟩) (by decide)
      · exact hB_iff v₃ hv3B {6, 7} (fun k => by
          fin_cases k <;> dsimp [pairs] <;>
            first
            | exact ⟨fun _ => by decide, fun _ => rfl⟩
            | exact ⟨fun h => by first | exact (h03 h).elim | exact (h13 h).elim | exact (h23 h).elim | exact (h34 h.symm).elim,
                     fun h => by exfalso; revert h; decide⟩) (by decide)
      · exact hB_iff v₄ hv4B {8, 9} (fun k => by
          fin_cases k <;> dsimp [pairs] <;>
            first
            | exact ⟨fun _ => by decide, fun _ => rfl⟩
            | exact ⟨fun h => by first | exact (h04 h).elim | exact (h14 h).elim | exact (h24 h).elim | exact (h34 h).elim,
                     fun h => by exfalso; revert h; decide⟩) (by decide)
  -- Now construct `miss : B → A`!
  have hmiss_ex : ∀ b : {x : V // x ∈ B}, ∃ a : {x : V // x ∈ A},
      ∀ x : {x : V // x ∈ A}, G.Adj x.1 b.1 ↔ x ≠ a := by
    intro b
    have hdiff : (A \ A.filter (G.Adj b.1)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hA4, hB3 b.1 b.2]
    obtain ⟨a0, ha0⟩ := Finset.card_eq_one.mp hdiff
    have ha0_mem : a0 ∈ A \ A.filter (G.Adj b.1) := ha0 ▸ Finset.mem_singleton_self a0
    obtain ⟨ha0A, ha0_not⟩ := Finset.mem_sdiff.mp ha0_mem
    refine ⟨⟨a0, ha0A⟩, fun x => ?_⟩
    constructor
    · intro hadj heq
      have hx_in : x.1 ∈ A.filter (G.Adj b.1) := Finset.mem_filter.mpr ⟨x.2, hadj.symm⟩
      subst heq; exact ha0_not hx_in
    · intro hne
      by_contra hnot
      have hx_diff : x.1 ∈ A \ A.filter (G.Adj b.1) :=
        Finset.mem_sdiff.mpr ⟨x.2, fun h => hnot (Finset.mem_filter.mp h).2.symm⟩
      rw [ha0, Finset.mem_singleton] at hx_diff
      exact hne (Subtype.ext hx_diff)
  let miss (b : {x : V // x ∈ B}) : {x : V // x ∈ A} := (hmiss_ex b).choose
  have hmiss_iff : ∀ (a : {x : V // x ∈ A}) (b : {x : V // x ∈ B}), G.Adj a.1 b.1 ↔ a ≠ miss b :=
    fun a b => (hmiss_ex b).choose_spec a
  have hfib_le2 : ∀ a : {x : V // x ∈ A},
      (Finset.univ.filter fun b : {x : V // x ∈ B} => miss b = a).card ≤ 2 := by
    intro a
    have hcard_adj : (Finset.univ.filter fun b : {x : V // x ∈ B} => miss b ≠ a).card =
        (B.filter (G.Adj a.1)).card := by
      refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
      · intro b hb
        have hne : a ≠ miss b := (Finset.mem_filter.mp hb).2.symm
        exact Finset.mem_filter.mpr ⟨b.2, (hmiss_iff a b).mpr hne⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro y hy
        obtain ⟨hyB, hadj⟩ := Finset.mem_filter.mp hy
        exact ⟨⟨y, hyB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hmiss_iff a ⟨y, hyB⟩).mp hadj).symm⟩, rfl⟩
    have hsum : (Finset.univ.filter fun b : {x : V // x ∈ B} => miss b = a).card +
        (Finset.univ.filter fun b : {x : V // x ∈ B} => miss b ≠ a).card = Fintype.card {x : V // x ∈ B} := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      rw [show (Finset.univ.filter fun b : {x : V // x ∈ B} => miss b = a) ∪
          (Finset.univ.filter fun b : {x : V // x ∈ B} => miss b ≠ a) = Finset.univ by
        ext b; simp [em], Finset.card_univ]
    have hBcard : Fintype.card {x : V // x ∈ B} = 5 := by simp [hB5]
    have h3 : 3 ≤ (B.filter (G.Adj a.1)).card := hA3 a.1 a.2
    omega
  -- By pigeonhole (`4 < 5`), pick `b₀ ≠ b₁` with `miss b₀ = miss b₁ =: a₀`!
  have hcard_lt : Fintype.card {x : V // x ∈ A} < Fintype.card {x : V // x ∈ B} := by
    simp [hA4, hB5]
  obtain ⟨b₀, b₁, hb01, hmiss01⟩ := Fintype.exists_ne_map_eq_of_card_lt miss hcard_lt
  set a₀ := miss b₀
  have hremB : ((Finset.univ.erase b₀).erase b₁).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb01.symm, Finset.mem_univ b₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ]
    simp [hB5]
  obtain ⟨b₂, b₃, b₄, hb23, hb24, hb34, hremB_eq⟩ := Finset.card_eq_three.mp hremB
  have hmem_rem : ∀ b : {x : V // x ∈ B}, b ∈ ({b₂, b₃, b₄} : Finset _) → b ≠ b₀ ∧ b ≠ b₁ := by
    intro b hb; rw [← hremB_eq] at hb
    exact ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hb)).1, (Finset.mem_erase.mp hb).1⟩
  have hb02 : b₀ ≠ b₂ := (hmem_rem b₂ (by simp)).1.symm
  have hb03 : b₀ ≠ b₃ := (hmem_rem b₃ (by simp)).1.symm
  have hb04 : b₀ ≠ b₄ := (hmem_rem b₄ (by simp)).1.symm
  have hb12 : b₁ ≠ b₂ := (hmem_rem b₂ (by simp)).2.symm
  have hb13 : b₁ ≠ b₃ := (hmem_rem b₃ (by simp)).2.symm
  have hb14 : b₁ ≠ b₄ := (hmem_rem b₄ (by simp)).2.symm
  -- No `b ∉ {b₀, b₁}` can also have `miss b = a₀` (else fiber has size `≥ 3`, contradicting `hfib_le2`)!
  have hmiss_ne_a0 : ∀ b : {x : V // x ∈ B}, b ≠ b₀ → b ≠ b₁ → miss b ≠ a₀ := by
    intro b hne0 hne1 hEq
    have hsub : ({b₀, b₁, b} : Finset _) ⊆ Finset.univ.filter fun x : {x : V // x ∈ B} => miss x = a₀ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss01.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
    have hcard3 : ({b₀, b₁, b} : Finset {x : V // x ∈ B}).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hb01, hne0.symm]), Finset.card_pair hne1.symm]
    have := Finset.card_le_card hsub
    have := hfib_le2 a₀; omega
  have hm20 : miss b₂ ≠ a₀ := hmiss_ne_a0 b₂ hb02.symm hb12.symm
  have hm30 : miss b₃ ≠ a₀ := hmiss_ne_a0 b₃ hb03.symm hb13.symm
  have hm40 : miss b₄ ≠ a₀ := hmiss_ne_a0 b₄ hb04.symm hb14.symm
  have hval_ne : ∀ {x y : {z : V // z ∈ A}}, x ≠ y → x.1 ≠ y.1 := fun h heq => h (Subtype.ext heq)
  have hval_neB : ∀ {x y : {z : V // z ∈ B}}, x ≠ y → x.1 ≠ y.1 := fun h heq => h (Subtype.ext heq)
  -- Case 1: `miss b₂, miss b₃, miss b₄` are pairwise distinct!
  by_cases hdist : miss b₂ ≠ miss b₃ ∧ miss b₂ ≠ miss b₄ ∧ miss b₃ ≠ miss b₄
  · exact hbuild10 a₀.1 (miss b₂).1 (miss b₃).1 (miss b₄).1 b₀.1 b₁.1 b₂.1 b₃.1 b₄.1
      a₀.2 (miss b₂).2 (miss b₃).2 (miss b₄).2
      (hval_ne hm20.symm) (hval_ne hm30.symm) (hval_ne hm40.symm)
      (hval_ne hdist.1) (hval_ne hdist.2.1) (hval_ne hdist.2.2)
      b₀.2 b₁.2 b₂.2 b₃.2 b₄.2
      (hval_neB hb01) (hval_neB hb02) (hval_neB hb03) (hval_neB hb04)
      (hval_neB hb12) (hval_neB hb13) (hval_neB hb14)
      (hval_neB hb23) (hval_neB hb24) (hval_neB hb34)
      ((hmiss_iff _ _).mpr hm20)
      ((hmiss_iff _ _).mpr hm30)
      ((hmiss_iff _ _).mpr (by rw [← hmiss01]; exact hm30))
      ((hmiss_iff _ _).mpr (by rw [← hmiss01]; exact hm20))
      ((hmiss_iff _ _).mpr hm20.symm)
      ((hmiss_iff _ _).mpr hdist.2.1.symm)
      ((hmiss_iff _ _).mpr hdist.2.2.symm)
      ((hmiss_iff _ _).mpr hdist.1)
      ((hmiss_iff _ _).mpr hdist.2.1)
      ((hmiss_iff _ _).mpr hm40.symm)
  · -- Case 2: two of `b₂, b₃, b₄` have the same `miss`! Pick permutation `(w₂, w₃, w₄)` with `miss w₂ = miss w₃`!
    have hpair_same : ∀ (w₂ w₃ w₄ : {x : V // x ∈ B}),
        w₂ ≠ b₀ → w₃ ≠ b₀ → w₄ ≠ b₀ → w₂ ≠ b₁ → w₃ ≠ b₁ → w₄ ≠ b₁ →
        w₂ ≠ w₃ → w₂ ≠ w₄ → w₃ ≠ w₄ → miss w₂ = miss w₃ → M.Supereulerian := by
      intro w₂ w₃ w₄ hw20 hw30 hw40 hw21 hw31 hw41 hw23 hw24 hw34 hmeq
      set a₁ := miss w₂
      set a₂ := miss w₄
      have ha10 : a₁ ≠ a₀ := hmiss_ne_a0 w₂ hw20 hw21
      have ha20 : a₂ ≠ a₀ := hmiss_ne_a0 w₄ hw40 hw41
      have ha21 : a₂ ≠ a₁ := by
        intro hEq
        have hsub : ({w₂, w₃, w₄} : Finset _) ⊆ Finset.univ.filter fun x : {x : V // x ∈ B} => miss x = a₁ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmeq.symm⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
        have hcard3 : ({w₂, w₃, w₄} : Finset {x : V // x ∈ B}).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hw23, hw24]), Finset.card_pair hw34]
        have := Finset.card_le_card hsub; have := hfib_le2 a₁; omega
      -- Pick the unique 4th vertex `a₃ ∈ A \ {a₀, a₁, a₂}`!
      have hremA : (Finset.univ \ ({a₀, a₁, a₂} : Finset {x : V // x ∈ A})).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_insert_of_notMem (by simp [ha10.symm, ha20.symm]), Finset.card_pair ha21.symm]
        simp [hA4]
      obtain ⟨a₃, ha3mem⟩ := hremA
      have ha3not := (Finset.mem_sdiff.mp ha3mem).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha3not
      obtain ⟨ha30, ha31, ha32⟩ := ha3not
      exact hbuild10 a₀.1 a₃.1 a₁.1 a₂.1 b₀.1 b₁.1 w₂.1 w₃.1 w₄.1
        a₀.2 a₃.2 a₁.2 a₂.2
        (hval_ne (Ne.symm ha30)) (hval_ne ha10.symm) (hval_ne ha20.symm)
        (hval_ne ha31) (hval_ne ha32) (hval_ne ha21.symm)
        b₀.2 b₁.2 w₂.2 w₃.2 w₄.2
        (hval_neB hb01) (hval_neB hw20.symm) (hval_neB hw30.symm) (hval_neB hw40.symm)
        (hval_neB hw21.symm) (hval_neB hw31.symm) (hval_neB hw41.symm)
        (hval_neB hw23) (hval_neB hw24) (hval_neB hw34)
        ((hmiss_iff _ _).mpr ha30)
        ((hmiss_iff _ _).mpr ha10)
        ((hmiss_iff _ _).mpr (by rw [← hmiss01]; exact ha10))
        ((hmiss_iff _ _).mpr (by rw [← hmiss01]; exact ha30))
        ((hmiss_iff _ _).mpr ha10.symm)
        ((hmiss_iff _ _).mpr ha21)
        ((hmiss_iff _ _).mpr (by rw [← hmeq]; exact ha21))
        ((hmiss_iff _ _).mpr (by rw [← hmeq]; exact ha31))
        ((hmiss_iff _ _).mpr ha32)
        ((hmiss_iff _ _).mpr ha20.symm)
    by_cases h23 : miss b₂ = miss b₃
    · exact hpair_same b₂ b₃ b₄ hb02.symm hb03.symm hb04.symm hb12.symm hb13.symm hb14.symm hb23 hb24 hb34 h23
    · by_cases h24 : miss b₂ = miss b₄
      · exact hpair_same b₂ b₄ b₃ hb02.symm hb04.symm hb03.symm hb12.symm hb14.symm hb13.symm hb24 hb23 hb34.symm h24
      · by_cases h34 : miss b₃ = miss b₄
        · exact hpair_same b₃ b₄ b₂ hb03.symm hb04.symm hb02.symm hb13.symm hb14.symm hb12.symm hb34 hb23.symm hb24.symm h34
        · exact (hdist ⟨h23, h24, h34⟩).elim

/-! #### Case `L = 8` and Collapsible-Reduction Theorem (`cf_supereulerian_of_3edgeConn_no_P10`) -/

/-- Any non-monochromatic independent triple in `C₈` is a rotation of `{0, 2, 5}`. -/
private lemma cf_fin8_triple_025 (a b c : Fin 8)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : a + 1 ≠ b ∧ b + 1 ≠ a) (h2 : a + 1 ≠ c ∧ c + 1 ≠ a) (h3 : b + 1 ≠ c ∧ c + 1 ≠ b)
    (hne : ¬((a.1 % 2 = 0 ∧ b.1 % 2 = 0 ∧ c.1 % 2 = 0) ∨
             (a.1 % 2 = 1 ∧ b.1 % 2 = 1 ∧ c.1 % 2 = 1))) :
    ∃ r : Fin 8, (r = a ∨ r = b ∨ r = c) ∧ (r + 2 = a ∨ r + 2 = b ∨ r + 2 = c) ∧
      (r + 5 = a ∨ r + 5 = b ∨ r + 5 = c) := by
  revert a b c; decide

/-- Every independent set of size `≥ 3` in `C₈` lies in `{0, 2, 4, 6}`, or in `{1, 3, 5, 7}`,
or contains a rotation `{r, r+2, r+5}`. -/
private lemma cf_fin8_indep3 (S : Finset (Fin 8)) (h3 : 3 ≤ S.card)
    (hind : ∀ i ∈ S, (i + 1) ∉ S) :
    S ⊆ {0, 2, 4, 6} ∨ S ⊆ {1, 3, 5, 7} ∨
    ∃ r : Fin 8, r ∈ S ∧ (r + 2) ∈ S ∧ (r + 5) ∈ S := by
  by_cases hev : S ⊆ {0, 2, 4, 6}
  · exact Or.inl hev
  · by_cases hod : S ⊆ {1, 3, 5, 7}
    · exact Or.inr (Or.inl hod)
    · right; right
      rw [Finset.not_subset] at hev hod
      obtain ⟨a, haS, ha_not_ev⟩ := hev
      obtain ⟨b, hbS, hb_not_od⟩ := hod
      have ha_od : a.1 % 2 = 1 := by fin_cases a <;> simp_all
      have hb_ev : b.1 % 2 = 0 := by fin_cases b <;> simp_all
      have hab : a ≠ b := fun h => by rw [h] at ha_od; omega
      have hrem : ((S.erase a).erase b).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbS⟩),
            Finset.card_erase_of_mem haS]; omega
      obtain ⟨c, hc⟩ := hrem
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
      have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
      have hna : ∀ x ∈ S, ∀ y ∈ S, x + 1 ≠ y ∧ y + 1 ≠ x := fun x hx y hy =>
        ⟨fun h => hind x hx (h ▸ hy), fun h => hind y hy (h ▸ hx)⟩
      obtain ⟨r, hr0, hr2, hr5⟩ := cf_fin8_triple_025 a b c hab hca.symm hcb.symm
        (hna a haS b hbS) (hna a haS c hcS) (hna b hbS c hcS) (by omega)
      refine ⟨r, ?_, ?_, ?_⟩
      · rcases hr0 with rfl | rfl | rfl <;> assumption
      · rcases hr2 with h | h | h <;> rw [h] <;> assumption
      · rcases hr5 with h | h | h <;> rw [h] <;> assumption

/-- Any two `≥ 3`-subsets of `{0, 2, 4, 6}` hit at least one antipodal pair `(0, 4), (4, 0), (2, 6), (6, 2)`. -/
private lemma cf_fin8_even_pair_hit (S₁ S₂ : Finset (Fin 8))
    (h1sub : S₁ ⊆ {0, 2, 4, 6}) (h2sub : S₂ ⊆ {0, 2, 4, 6})
    (h1card : 3 ≤ S₁.card) (h2card : 3 ≤ S₂.card) :
    ((0 : Fin 8) ∈ S₁ ∧ (4 : Fin 8) ∈ S₂) ∨ ((4 : Fin 8) ∈ S₁ ∧ (0 : Fin 8) ∈ S₂) ∨
    ((2 : Fin 8) ∈ S₁ ∧ (6 : Fin 8) ∈ S₂) ∨ ((6 : Fin 8) ∈ S₁ ∧ (2 : Fin 8) ∈ S₂) := by
  have hhit : ∀ (S : Finset (Fin 8)), S ⊆ {0, 2, 4, 6} → 3 ≤ S.card →
      ∀ (x y : Fin 8), (x = 0 ∧ y = 4) ∨ (x = 2 ∧ y = 6) → x ∈ S ∨ y ∈ S := by
    intro S hsub hc x y hxy
    by_contra hno; push Not at hno
    have hs : S ⊆ ({0, 2, 4, 6} : Finset (Fin 8)) \ {x, y} :=
      Finset.subset_sdiff.mpr ⟨hsub, Finset.disjoint_right.mpr fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact hno.1; exact hno.2]⟩
    have hle := Finset.card_le_card hs
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2 : (({0, 2, 4, 6} : Finset (Fin 8)) \ {0, 4}).card = 2 := by decide
      omega
    · have h2 : (({0, 2, 4, 6} : Finset (Fin 8)) \ {2, 6}).card = 2 := by decide
      omega
  by_cases h04 : (0 : Fin 8) ∈ S₁ ∧ (4 : Fin 8) ∈ S₁
  · rcases hhit S₂ h2sub h2card 0 4 (Or.inl ⟨rfl, rfl⟩) with h0 | h4
    · exact Or.inr (Or.inl ⟨h04.2, h0⟩)
    · exact Or.inl ⟨h04.1, h4⟩
  · have h26 : (2 : Fin 8) ∈ S₁ ∧ (6 : Fin 8) ∈ S₁ := by
      have hmiss04 : (0 : Fin 8) ∉ S₁ ∨ (4 : Fin 8) ∉ S₁ := not_and_or.mp h04
      constructor
      · by_contra h2
        rcases hmiss04 with h0 | h4
        · have hs : S₁ ⊆ {4, 6} := fun z hz => by
            have := h1sub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl <;> tauto
          have := le_trans (Finset.card_le_card hs) (Finset.card_le_two (a := (4 : Fin 8)) (b := 6)); omega
        · have hs : S₁ ⊆ {0, 6} := fun z hz => by
            have := h1sub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl <;> tauto
          have := le_trans (Finset.card_le_card hs) (Finset.card_le_two (a := (0 : Fin 8)) (b := 6)); omega
      · by_contra h6
        rcases hmiss04 with h0 | h4
        · have hs : S₁ ⊆ {2, 4} := fun z hz => by
            have := h1sub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl <;> tauto
          have := le_trans (Finset.card_le_card hs) (Finset.card_le_two (a := (2 : Fin 8)) (b := 4)); omega
        · have hs : S₁ ⊆ {0, 2} := fun z hz => by
            have := h1sub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl <;> tauto
          have := le_trans (Finset.card_le_card hs) (Finset.card_le_two (a := (0 : Fin 8)) (b := 2)); omega
    rcases hhit S₂ h2sub h2card 2 6 (Or.inr ⟨rfl, rfl⟩) with h2 | h6
    · exact Or.inr (Or.inr (Or.inr ⟨h26.2, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h26.1, h6⟩))

/-- **Case `L = 8`**: every reduced 3-edge-connected `P₁₀`-free multigraph whose longest simple
cycle has length `8` (and is non-spanning) is supereulerian (uniquely via the 9-vertex `(4, 5)`
bipartite extremal configuration). -/
private lemma cf_supereulerian_of_longest_cycle_8 {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) [DecidableRel (M.toSimpleGraph Finset.univ).Adj]
    (hcard2 : 2 ≤ Fintype.card V) (h3 : M.Is3EdgeConn) (hnoP10 : M.NoSimplePath 10)
    (hnoCol : ∀ K : Finset V, 2 ≤ K.card → ¬M.IsCollapsible K)
    {C : List V} (hC : IsSimpleCycle (M.toSimpleGraph Finset.univ) C)
    (hmax : ∀ C' : List V, IsSimpleCycle (M.toSimpleGraph Finset.univ) C' → C'.length ≤ C.length)
    (hL8 : C.length = 8) (hI_ne : ∃ w : V, w ∉ C) :
    M.Supereulerian := by
  let G := M.toSimpleGraph Finset.univ
  obtain ⟨_, htri, hmin3, hdegSum_le⟩ := cf_reduced_props M hcard2 h3 hnoCol
  -- `G` is connected (since `M` is 3-edge-connected)!
  have hGconn : G.Connected := by
    classical
    have : Nonempty V := ⟨C[0]'(by omega)⟩
    refine ⟨fun u v => ?_⟩
    by_contra hnr
    let Comp : Finset V := Finset.univ.filter fun x => G.Reachable u x
    have hComp_ne : Comp.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩
    have hComp_univ : Comp ≠ Finset.univ := fun h => hnr (Finset.mem_filter.mp (h ▸ Finset.mem_univ v)).2
    have hcut3 := h3 Comp hComp_ne hComp_univ
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < M.cutSize Comp)
    have hadj : G.Adj (M.end₁ e) (M.end₂ e) := ⟨e, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.trans hadj.reachable⟩)
    · exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.trans hadj.symm.reachable⟩)
  -- Step 1: `I = univ \ C` is independent!
  have hI_ind : ∀ u v : V, u ∉ C → v ∉ C → ¬G.Adj u v := by
    intro u v hu hv huv
    have hCne : C ≠ [] := fun h => by simp [h] at hL8
    obtain ⟨w0⟩ := hGconn u (C.head hCne)
    have hwc : ∀ {a b : V} (q : G.Walk a b), q.support.IsChain G.Adj := by
      intro a b q; induction q with
      | nil => simp
      | cons h r ih =>
        rw [Walk.support_cons]; cases r with
        | nil => exact List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩
        | cons h' r' => exact List.isChain_cons_cons.mpr ⟨h, ih⟩
    obtain ⟨W, hWne, hWnd, hWch, hWh, hWl, hWnoS, hWnoG, _⟩ :=
      cf_exists_min_chain G.Adj (fun x => x = u ∨ x = v) (fun x => x ∈ C)
        ⟨w0.support, w0.support_ne_nil, hwc w0, by simp, by simp [List.head_mem hCne]⟩
    have hWlen2 : 2 ≤ W.length := by
      have hpos := List.length_pos_of_ne_nil hWne
      by_contra hlt; have h1 : W.length = 1 := by omega
      have heq : W.head hWne = W.getLast hWne := by
        rw [List.head_eq_getElem_zero hWne, List.getLast_eq_getElem hWne]; congr 1; omega
      rcases hWh with p | p
      · exact hu (p ▸ heq ▸ hWl)
      · exact hv (p ▸ heq ▸ hWl)
    let oth : V := if W.head hWne = u then v else u
    have hoth_adj : G.Adj oth (W.head hWne) := by
      dsimp only [oth]; rcases hWh with p | p
      · simp only [p, ↓reduceIte]; exact huv.symm
      · have hne : W.head hWne ≠ u := p ▸ huv.ne.symm
        simp only [hne, ↓reduceIte]; rw [p]; exact huv
    have hoth_notC : oth ∉ C := by dsimp only [oth]; split_ifs <;> assumption
    have hoth_notW : oth ∉ W := by
      intro hm; obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hm
      by_cases hi0 : i = 0
      · have h0 : W.head hWne = oth := by
          rw [List.head_eq_getElem_zero hWne, ← hi_eq]; congr 1; exact hi0.symm
        dsimp only [oth] at h0
        rcases hWh with p | p
        · simp only [p, ↓reduceIte] at h0; exact huv.ne h0
        · have hne : W.head hWne ≠ u := p ▸ huv.ne.symm
          simp only [hne, ↓reduceIte] at h0
      · refine hWnoS i hi (by omega) ?_
        rw [hi_eq]; dsimp only [oth]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    obtain ⟨k, hk, hCk⟩ := List.getElem_of_mem hWl
    let Crot := C.drop k ++ C.take k
    have hCrot_cyc := cf_cycle_rotate hC k hk
    have hCrot_len : Crot.length = 8 := by simp [Crot, hL8]; omega
    have hCrot_ne : Crot ≠ [] := fun h => by simp [h] at hCrot_len
    have hCrot_mem : ∀ x, x ∈ Crot ↔ x ∈ C := fun x =>
      (List.perm_append_comm.trans (by rw [List.take_append_drop])).mem_iff
    have hCrot_head : Crot.head hCrot_ne = W.getLast hWne := by
      rw [List.head_eq_getElem_zero hCrot_ne]; dsimp only [Crot]
      rw [List.getElem_append_left (by simp [hL8]; omega)]; simp [hCk]
    let Wpre := W.dropLast
    have hWpre_len : Wpre.length = W.length - 1 := List.length_dropLast
    have hWpre_ne : Wpre ≠ [] := fun h => by simp [h] at hWpre_len; omega
    have hWpre_disj : ∀ x ∈ Wpre, x ∉ Crot := by
      intro x hx hxC
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hiW : i < W.length := by omega
      have hget : Wpre[i]'hi = W[i]'hiW := List.getElem_dropLast hi
      exact hWnoG i hiW (by omega) ((hCrot_mem _).mp (hget ▸ hxC))
    let P : List V := oth :: (Wpre ++ Crot)
    have hPnd : P.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hWnd.sublist (List.dropLast_sublist W),
        hCrot_cyc.2.1, fun a ha b hb heq => hWpre_disj a ha (heq ▸ hb)⟩⟩
      simp only [List.mem_append, not_or]
      exact ⟨fun h => hoth_notW (List.dropLast_subset W h), fun h => hoth_notC ((hCrot_mem oth).mp h)⟩
    have hPch : P.IsChain G.Adj := by
      have hWC_ch : (Wpre ++ Crot).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hWch.prefix (List.dropLast_prefix W), cf_cycle_isChain hCrot_cyc, fun x hx y hy => ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast hWpre_ne] at hx
        rw [Option.mem_def, List.head?_eq_some_head hCrot_ne] at hy
        rw [← Option.some.inj hx, ← Option.some.inj hy, hCrot_head,
            List.getLast_eq_getElem hWpre_ne, List.getLast_eq_getElem hWne]
        have h1 : Wpre[Wpre.length - 1]'(by omega) = W[W.length - 2]'(by omega) := by
          rw [List.getElem_dropLast]; congr 1; omega
        rw [h1]
        have hstep := List.isChain_iff_getElem.mp hWch (W.length - 2) (by omega)
        simpa [show W.length - 2 + 1 = W.length - 1 by omega] using hstep
      cases hWpeq : Wpre with
      | nil => exact (hWpre_ne hWpeq).elim
      | cons wp0 wpt =>
        have hwp0 : wp0 = W.head hWne := by
          have h0 : Wpre[0]'(List.length_pos_of_ne_nil hWpre_ne) = wp0 := by simp [hWpeq]
          rw [← h0, List.getElem_dropLast, List.head_eq_getElem_zero hWne]
        dsimp only [P]; rw [hWpeq]
        exact List.isChain_cons_cons.mpr ⟨hwp0.symm ▸ hoth_adj, by simpa [hWpeq] using hWC_ch⟩
    have hlt10 := hnoP10 P hPnd hPch
    simp only [P, List.length_cons, List.length_append, hWpre_len, hCrot_len] at hlt10
    omega
  -- Helper: for ANY 8-cycle `C'` with `C'.mem = C.mem`, `N_{C'}(I)` is independent in `C'`, and `{0, 2, 5}` is impossible!
  have hNC_ind : ∀ (C' : List V) (hC' : IsSimpleCycle G C') (h8 : C'.length = 8)
      (hmem' : ∀ x, x ∈ C' ↔ x ∈ C) (w₁ w₂ : V) (i : Fin 8),
      w₁ ∉ C' → w₂ ∉ C' → G.Adj w₁ (C'[i.1]'(by omega)) → G.Adj w₂ (C'[(i + 1).1]'(by omega)) → False := by
    intro C' hC' h8 hmem' w₁ w₂ i hw1 hw2 h1 h2
    by_cases hweq : w₁ = w₂
    · subst hweq
      have hv := hC'.2.2 ⟨i.1, by omega⟩
      have hmod : (i.1 + 1) % C'.length = (i + 1).1 := by rw [h8]; fin_cases i <;> rfl
      have hadj : G.Adj (C'[i.1]'(by omega)) (C'[(i + 1).1]'(by omega)) := by simpa only [hmod] using hv
      exact htri w₁ _ _ ⟨h1, hadj, h2.symm⟩
    · let k := (i + 1).1
      let Crot := C'.drop k ++ C'.take k
      have hCrot_cyc := cf_cycle_rotate hC' k (by omega)
      have hCrot_len : Crot.length = 8 := by simp [Crot, h8]; omega
      have hCrot_ne : Crot ≠ [] := fun h => by simp [h] at hCrot_len
      have hCrot_mem : ∀ x, x ∈ Crot ↔ x ∈ C' := fun x =>
        (List.perm_append_comm.trans (by rw [List.take_append_drop])).mem_iff
      have hget0 : Crot.head hCrot_ne = C'[(i + 1).1]'(by omega) := by
        rw [List.head_eq_getElem_zero hCrot_ne]; dsimp only [Crot, k]
        rw [List.getElem_append_left (by simp [h8])]; simp
      have hget7 : Crot.getLast hCrot_ne = C'[i.1]'(by omega) := by
        rw [List.getLast_eq_getElem hCrot_ne]
        have h7 : Crot.length - 1 = 7 := by omega
        simp only [h7]
        dsimp only [Crot, k]
        by_cases hk0 : (i + 1).1 = 0
        · rw [List.getElem_append_left (by simp [h8, hk0])]
          simp only [List.getElem_drop, hk0, Nat.zero_add]; congr 1
          clear * - hk0; revert hk0; revert i; decide
        · rw [List.getElem_append_right (by simp [h8]; omega)]
          simp only [List.length_drop, List.getElem_take, h8]; congr 1
          clear * - hk0; revert hk0; revert i; decide
      let P : List V := w₂ :: (Crot ++ [w₁])
      have hPnd : P.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hCrot_cyc.2.1, List.nodup_singleton w₁,
          fun a ha b hb heq => hw1 ((hCrot_mem w₁).mp (List.mem_singleton.mp hb ▸ heq ▸ ha))⟩⟩
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨fun h => hw2 ((hCrot_mem w₂).mp h), Ne.symm hweq⟩
      have hPch : P.IsChain G.Adj := by
        have hCw1 : (Crot ++ [w₁]).IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨cf_cycle_isChain hCrot_cyc, List.isChain_singleton w₁, fun x hx y hy => ?_⟩
          rw [Option.mem_def, List.getLast?_eq_some_getLast hCrot_ne] at hx
          simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hy
          rw [← Option.some.inj hx, ← hy, hget7]; exact h1.symm
        cases hCeq : Crot with
        | nil => exact (hCrot_ne hCeq).elim
        | cons c0 ct =>
          have hc0 : c0 = C'[(i + 1).1]'(by omega) := by simpa [hCeq] using hget0
          dsimp only [P]; rw [hCeq]
          exact List.isChain_cons_cons.mpr ⟨hc0.symm ▸ h2, by simpa [hCeq] using hCw1⟩
      have hlt10 := hnoP10 P hPnd hPch
      simp only [P, List.length_cons, List.length_append, hCrot_len] at hlt10
      omega
  -- Step 3: Kill `{0, 2, 5}` on ANY 8-cycle `C'` with `C'.mem = C.mem`!
  have hno_025 : ∀ (C' : List V) (hC' : IsSimpleCycle G C') (h8 : C'.length = 8)
      (hmem' : ∀ x, x ∈ C' ↔ x ∈ C) (w₀ : V), w₀ ∉ C' →
      G.Adj w₀ (C'[0]'(by omega)) → G.Adj w₀ (C'[2]'(by omega)) → G.Adj w₀ (C'[5]'(by omega)) → False := by
    intro C' hC' h8 hmem' w₀ hw0 hw0_0 hw0_2 hw0_5
    let c (i : Fin 8) : V := C'[i.1]'(by omega)
    have hc_inj : Function.Injective c := fun i j hij => by
      have h := (List.nodup_iff_injective_getElem.mp hC'.2.1) (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
      exact Fin.ext (by simpa using congrArg Fin.val h)
    have hne_c : ∀ i j : Fin 8, i ≠ j → c i ≠ c j := fun i j hij h => hij (hc_inj h)
    have hc_adj : ∀ i : Fin 8, G.Adj (c i) (c (i + 1)) := fun i => by
      have hv := hC'.2.2 ⟨i.1, by omega⟩
      have hmod : (i.1 + 1) % C'.length = (i + 1).1 := by rw [h8]; fin_cases i <;> rfl
      simpa only [c, hmod] using hv
    have hc_ne_w : ∀ i : Fin 8, w₀ ≠ c i := fun i h => hw0 (h ▸ List.getElem_mem _)
    have hkill9 : ∀ (Z : List V) (hZ9 : 9 ≤ Z.length), Z.Nodup → Z.IsChain G.Adj →
        G.Adj (Z.getLast (fun h => by simp [h] at hZ9)) (Z.head (fun h => by simp [h] at hZ9)) → False := by
      intro Z hZ9 hZnd hZch hZcl
      have := hmax Z (cf_isSimpleCycle_of_chain (by omega) hZnd hZch hZcl)
      omega
    -- None of `c 1, c 3, c 4, c 6, c 7` sees any vertex outside `C'`!
    have hinC' : ∀ (k : Fin 8), (k = 1 ∨ k = 3 ∨ k = 4) → ∀ y : V, G.Adj (c k) y → ∃ j : Fin 8, y = c j := by
      intro k hk y hky
      by_cases hyC' : y ∈ C'
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyC'; exact ⟨⟨idx, by omega⟩, rfl⟩
      · exfalso
        rcases hk with rfl | rfl | rfl
        · exact hNC_ind C' hC' h8 hmem' w₀ y 0 hw0 hyC' hw0_0 hky.symm
        · exact hNC_ind C' hC' h8 hmem' w₀ y 2 hw0 hyC' hw0_2 hky.symm
        · exact hNC_ind C' hC' h8 hmem' y w₀ 4 hyC' hw0 hky.symm hw0_5
    have hn14 : ¬G.Adj (c 1) (c 4) := fun h14 => by
      refine hkill9 [w₀, c 2, c 3, c 4, c 1, c 0, c 7, c 6, c 5] (by simp) ?_ ?_ hw0_5.symm
      · simp [hne_c, hc_ne_w]
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hw0_2, hc_adj 2, hc_adj 3, h14.symm, (hc_adj 0).symm, (hc_adj 7).symm, (hc_adj 6).symm, (hc_adj 5).symm⟩
    have hn16 : ¬G.Adj (c 1) (c 6) := fun h16 => by
      refine hkill9 [w₀, c 0, c 7, c 6, c 1, c 2, c 3, c 4, c 5] (by simp) ?_ ?_ hw0_5.symm
      · simp [hne_c, hc_ne_w]
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hw0_0, (hc_adj 7).symm, (hc_adj 6).symm, h16.symm, hc_adj 1, hc_adj 2, hc_adj 3, hc_adj 4⟩
    have hc15 : G.Adj (c 1) (c 5) := cf_adj_third_of_deg3 (hmin3 (c 1)) fun y hy => by
      obtain ⟨j, rfl⟩ := hinC' 1 (Or.inl rfl) y hy
      fin_cases j
      · exact Or.inl rfl
      · exact (G.loopless.irrefl _ hy).elim
      · exact Or.inr (Or.inl rfl)
      · exact (htri (c 1) (c 2) (c 3) ⟨hc_adj 1, hc_adj 2, hy.symm⟩).elim
      · exact (hn14 hy).elim
      · exact Or.inr (Or.inr rfl)
      · exact (hn16 hy).elim
      · exact (htri (c 7) (c 0) (c 1) ⟨hc_adj 7, hc_adj 0, hy⟩).elim
    have hn47 : ¬G.Adj (c 4) (c 7) := fun h47 => by
      refine hkill9 [w₀, c 0, c 1, c 2, c 3, c 4, c 7, c 6, c 5] (by simp) ?_ ?_ hw0_5.symm
      · simp [hne_c, hc_ne_w]
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hw0_0, hc_adj 0, hc_adj 1, hc_adj 2, hc_adj 3, h47, (hc_adj 6).symm, (hc_adj 5).symm⟩
    have hc40 : G.Adj (c 4) (c 0) := cf_adj_third_of_deg3 (hmin3 (c 4)) fun y hy => by
      obtain ⟨j, rfl⟩ := hinC' 4 (Or.inr (Or.inr rfl)) y hy
      fin_cases j
      · exact Or.inr (Or.inr rfl)
      · exact (hn14 hy.symm).elim
      · exact (htri (c 2) (c 3) (c 4) ⟨hc_adj 2, hc_adj 3, hy⟩).elim
      · exact Or.inl rfl
      · exact (G.loopless.irrefl _ hy).elim
      · exact Or.inr (Or.inl rfl)
      · exact (htri (c 4) (c 5) (c 6) ⟨hc_adj 4, hc_adj 5, hy.symm⟩).elim
      · exact (hn47 hy).elim
    have hn36 : ¬G.Adj (c 3) (c 6) := fun h36 => by
      refine hkill9 [w₀, c 2, c 1, c 0, c 7, c 6, c 3, c 4, c 5] (by simp) ?_ ?_ hw0_5.symm
      · simp [hne_c, hc_ne_w]
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hw0_2, (hc_adj 1).symm, (hc_adj 0).symm, (hc_adj 7).symm, (hc_adj 6).symm, h36.symm, hc_adj 3, hc_adj 4⟩
    have hc37 : G.Adj (c 3) (c 7) := cf_adj_third_of_deg3 (hmin3 (c 3)) fun y hy => by
      obtain ⟨j, rfl⟩ := hinC' 3 (Or.inr (Or.inl rfl)) y hy
      fin_cases j
      · exact (htri (c 0) (c 3) (c 4) ⟨hy.symm, hc_adj 3, hc40⟩).elim
      · exact (htri (c 1) (c 2) (c 3) ⟨hc_adj 1, hc_adj 2, hy⟩).elim
      · exact Or.inl rfl
      · exact (G.loopless.irrefl _ hy).elim
      · exact Or.inr (Or.inl rfl)
      · exact (htri (c 3) (c 4) (c 5) ⟨hc_adj 3, hc_adj 4, hy.symm⟩).elim
      · exact (hn36 hy).elim
      · exact Or.inr (Or.inr rfl)
    -- Final contradiction: `C₉ = [w₀, c 0, c 4, c 3, c 7, c 6, c 5, c 1, c 2]`!
    refine hkill9 [w₀, c 0, c 4, c 3, c 7, c 6, c 5, c 1, c 2] (by simp) ?_ ?_ hw0_2.symm
    · simp [hne_c, hc_ne_w]
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hw0_0, hc40.symm, (hc_adj 3).symm, hc37, (hc_adj 6).symm, (hc_adj 5).symm, hc15.symm, hc_adj 1⟩
  -- Step 4: Classify `N_C(w₀)` for some `w₀ ∉ C` and rotate `C` by 0 or 1 so `N_{C'}(w₀) ⊆ {0, 2, 4, 6}`!
  obtain ⟨w₀, hw0⟩ := hI_ne
  let Sw0 : Finset (Fin 8) := Finset.univ.filter fun i : Fin 8 => G.Adj w₀ (C[i.1]'(by omega))
  have hc0_inj : Function.Injective (fun i : Fin 8 => C[i.1]'(by omega)) := fun i j hij => by
    have h := (List.nodup_iff_injective_getElem.mp hC.2.1) (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hSw0_card : Sw0.card = (Finset.univ.filter (G.Adj w₀)).card := by
    refine Finset.card_bij (fun i _ => C[i.1]'(by omega)) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ h; exact hc0_inj h
    · intro y hy
      have hwy : G.Adj w₀ y := (Finset.mem_filter.mp hy).2
      have hyC : y ∈ C := by by_contra h; exact hI_ind w₀ y hw0 h hwy
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyC
      exact ⟨⟨idx, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩, rfl⟩
  have hSw0_ind : ∀ i ∈ Sw0, (i + 1) ∉ Sw0 := fun i hi hi1 =>
    hNC_ind C hC hL8 (fun _ => Iff.rfl) w₀ w₀ i hw0 hw0 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2
  have hex_even_C : ∃ (C' : List V) (h8 : C'.length = 8), IsSimpleCycle G C' ∧ (∀ x, x ∈ C' ↔ x ∈ C) ∧
      (Finset.univ.filter fun i : Fin 8 => G.Adj w₀ (C'[i.1]'(by omega))) ⊆ {0, 2, 4, 6} := by
    rcases cf_fin8_indep3 Sw0 (by rw [hSw0_card]; exact hmin3 w₀) hSw0_ind with hev | hod | ⟨r, hr0, hr2, hr5⟩
    · exact ⟨C, hL8, hC, fun _ => Iff.rfl, hev⟩
    · let C1 := C.drop 1 ++ C.take 1
      have hC1_8 : C1.length = 8 := by simp [C1, hL8]
      have hC1_mem : ∀ x, x ∈ C1 ↔ x ∈ C := fun x =>
        (List.perm_append_comm.trans (by rw [List.take_append_drop])).mem_iff
      refine ⟨C1, hC1_8, cf_cycle_rotate hC 1 (by omega), hC1_mem, fun i hi => ?_⟩
      have hget : C1[i.1]'(by omega) = C[(i + 1).1]'(by omega) := by
        dsimp only [C1]
        by_cases hlt : i.1 < 7
        · rw [List.getElem_append_left (by simp [hL8]; omega)]; simp only [List.getElem_drop]; congr 1
          clear * - hlt; revert hlt; revert i; decide
        · rw [List.getElem_append_right (by simp [hL8]; omega)]; simp only [List.length_drop, List.getElem_take, hL8]
          congr 1; clear * - hlt; revert hlt; revert i; decide
      have hadj : G.Adj w₀ (C[(i + 1).1]'(by omega)) := hget ▸ (Finset.mem_filter.mp hi).2
      have hmem : i + 1 ∈ ({1, 3, 5, 7} : Finset (Fin 8)) := hod (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
      clear * - hmem; revert hmem; revert i; decide
    · exfalso
      let Cr := C.drop r.1 ++ C.take r.1
      have hCr8 : Cr.length = 8 := by simp [Cr, hL8]
      have hCr_mem : ∀ x, x ∈ Cr ↔ x ∈ C := fun x =>
        (List.perm_append_comm.trans (by rw [List.take_append_drop])).mem_iff
      have hget : ∀ j : Fin 8, Cr[j.1]'(by omega) = C[(j + r).1]'(by omega) := fun j => by
        dsimp only [Cr]
        by_cases hlt : j.1 < 8 - r.1
        · rw [List.getElem_append_left (by simp [hL8]; omega)]; simp only [List.getElem_drop]; congr 1
          have : (j + r).1 = (j.1 + r.1) % 8 := rfl
          rw [this, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [List.getElem_append_right (by simp [hL8]; omega)]; simp only [List.length_drop, List.getElem_take, hL8]; congr 1
          have : (j + r).1 = (j.1 + r.1) % 8 := rfl
          rw [this, show j.1 + r.1 = (j.1 - (8 - r.1)) + 8 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm0 : G.Adj w₀ (Cr[0]'(by omega)) := by
        have h0 := (Finset.mem_filter.mp hr0).2
        have heq : Cr[0]'(by omega) = C[r.1]'(by omega) := (hget 0).trans (by congr 1; simp)
        exact heq.symm ▸ h0
      have hm2 : G.Adj w₀ (Cr[2]'(by omega)) := by
        have h2 := (Finset.mem_filter.mp hr2).2
        have heq : Cr[2]'(by omega) = C[(r + 2).1]'(by omega) := (hget 2).trans (by congr 1; rw [add_comm])
        exact heq.symm ▸ h2
      have hm5 : G.Adj w₀ (Cr[5]'(by omega)) := by
        have h5 := (Finset.mem_filter.mp hr5).2
        have heq : Cr[5]'(by omega) = C[(r + 5).1]'(by omega) := (hget 5).trans (by congr 1; rw [add_comm])
        exact heq.symm ▸ h5
      exact hno_025 Cr (cf_cycle_rotate hC r.1 (by omega)) hCr8 hCr_mem w₀ (fun h => hw0 ((hCr_mem w₀).mp h)) hm0 hm2 hm5
  obtain ⟨C', h8, hC', hC'mem, hw0_even⟩ := hex_even_C
  have hw0' : w₀ ∉ C' := fun h => hw0 ((hC'mem w₀).mp h)
  let c (i : Fin 8) : V := C'[i.1]'(by omega)
  have hc_inj : Function.Injective c := fun i j hij => by
    have h := (List.nodup_iff_injective_getElem.mp hC'.2.1) (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hne_c : ∀ i j : Fin 8, i ≠ j → c i ≠ c j := fun i j hij h => hij (hc_inj h)
  have hc_adj : ∀ i : Fin 8, G.Adj (c i) (c (i + 1)) := fun i => by
    have hv := hC'.2.2 ⟨i.1, by omega⟩
    have hmod : (i.1 + 1) % C'.length = (i + 1).1 := by rw [h8]; fin_cases i <;> rfl
    simpa only [c, hmod] using hv
  have hc_ne_w : ∀ (w : V), w ∉ C' → ∀ i : Fin 8, w ≠ c i := fun w hw i h => hw (h ▸ List.getElem_mem _)
  let Sw (w : V) : Finset (Fin 8) := Finset.univ.filter fun i : Fin 8 => G.Adj w (c i)
  have hSw_card : ∀ w : V, w ∉ C' → (Sw w).card = (Finset.univ.filter (G.Adj w)).card := by
    intro w hw
    refine Finset.card_bij (fun i _ => c i) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ h; exact hc_inj h
    · intro y hy
      have hwy : G.Adj w y := (Finset.mem_filter.mp hy).2
      have hyC' : y ∈ C' := by
        by_contra h; exact hI_ind w y (fun hm => hw ((hC'mem w).mpr hm)) (fun hm => h ((hC'mem y).mpr hm)) hwy
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyC'
      exact ⟨⟨idx, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩, rfl⟩
  -- Step 5: EVERY `w ∉ C'` has `Sw w ⊆ {0, 2, 4, 6}`!
  have hall_even : ∀ w : V, w ∉ C' → Sw w ⊆ {0, 2, 4, 6} := by
    intro w hw i hi
    have hwi : G.Adj w (c i) := (Finset.mem_filter.mp hi).2
    by_contra hnotEv
    -- `i ∈ {1, 3, 5, 7}`, so `i - 1` and `i + 1` are two distinct elements of `{0, 2, 4, 6}`!
    -- Since `Sw w₀ ⊆ {0, 2, 4, 6}` has card `≥ 3`, at least one of `i - 1, i + 1` is in `Sw w₀`!
    have hhit : (i + 7) ∈ Sw w₀ ∨ (i + 1) ∈ Sw w₀ := by
      by_contra hno; push Not at hno
      have hs : Sw w₀ ⊆ ({0, 2, 4, 6} : Finset (Fin 8)) \ {i + 7, i + 1} :=
        Finset.subset_sdiff.mpr ⟨hw0_even, Finset.disjoint_right.mpr fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> [exact hno.1; exact hno.2]⟩
      have hle := Finset.card_le_card hs
      have h3 : 3 ≤ (Sw w₀).card := by rw [hSw_card w₀ hw0']; exact hmin3 w₀
      have h2 : (({0, 2, 4, 6} : Finset (Fin 8)) \ {i + 7, i + 1}).card = 2 := by
        clear * - hnotEv; revert hnotEv; revert i; decide
      omega
    rcases hhit with hprev | hnext
    · have hp : G.Adj w₀ (c (i + 7)) := (Finset.mem_filter.mp hprev).2
      have hsucc : (i + 7) + 1 = i := by fin_cases i <;> rfl
      exact hNC_ind C' hC' h8 hC'mem w₀ w (i + 7) hw0' hw hp (by simpa only [c, hsucc] using hwi)
    · have hn : G.Adj w₀ (c (i + 1)) := (Finset.mem_filter.mp hnext).2
      exact hNC_ind C' hC' h8 hC'mem w w₀ i hw hw0' hwi hn
  -- Step 6: Kill `c 1 ~ c 5` and `c 3 ~ c 7`!
  let I' : Finset V := Finset.univ \ C'.toFinset
  have hw0I' : w₀ ∈ I' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hw0' (List.mem_toFinset.mp h)⟩
  have hn15_37 : ¬G.Adj (c 1) (c 5) ∧ ¬G.Adj (c 3) (c 7) := by
    have hkillP10 : ∀ (P : List V), P.length = 10 → P.Nodup → P.IsChain G.Adj → False := fun P h10 hnd hch => by
      have := hnoP10 P hnd hch; omega
    have hkillC9 : ∀ (Z : List V) (hZ9 : 9 ≤ Z.length), Z.Nodup → Z.IsChain G.Adj →
        G.Adj (Z.getLast (fun h => by simp [h] at hZ9)) (Z.head (fun h => by simp [h] at hZ9)) → False := by
      intro Z hZ9 hZnd hZch hZcl
      have := hmax Z (cf_isSimpleCycle_of_chain (by omega) hZnd hZch hZcl); omega
    by_cases hI2 : 2 ≤ I'.card
    · obtain ⟨w₁, hw1I, w₂, hw2I, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < I'.card)
      have hw1 : w₁ ∉ C' := fun h => (Finset.mem_sdiff.mp hw1I).2 (List.mem_toFinset.mpr h)
      have hw2 : w₂ ∉ C' := fun h => (Finset.mem_sdiff.mp hw2I).2 (List.mem_toFinset.mpr h)
      have hhit := cf_fin8_even_pair_hit (Sw w₁) (Sw w₂) (hall_even w₁ hw1) (hall_even w₂ hw2)
        (by rw [hSw_card w₁ hw1]; exact hmin3 w₁) (by rw [hSw_card w₂ hw2]; exact hmin3 w₂)
      have hkill15_04 : ∀ (u₁ u₂ : V), u₁ ∉ C' → u₂ ∉ C' → u₁ ≠ u₂ →
          G.Adj u₁ (c 0) → G.Adj u₂ (c 4) → G.Adj (c 1) (c 5) → False := by
        intro u₁ u₂ hu1 hu2 hu12 h0 h4 h15
        refine hkillP10 [u₁, c 0, c 7, c 6, c 5, c 1, c 2, c 3, c 4, u₂] rfl ?_ ?_
        · simp [hne_c, hc_ne_w u₁ hu1, (hc_ne_w u₂ hu2 _).symm, hu12]
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨h0, (hc_adj 7).symm, (hc_adj 6).symm, (hc_adj 5).symm, h15.symm, hc_adj 1, hc_adj 2, hc_adj 3, h4.symm⟩
      have hkill15_26 : ∀ (u₁ u₂ : V), u₁ ∉ C' → u₂ ∉ C' → u₁ ≠ u₂ →
          G.Adj u₁ (c 2) → G.Adj u₂ (c 6) → G.Adj (c 1) (c 5) → False := by
        intro u₁ u₂ hu1 hu2 hu12 h2 h6 h15
        refine hkillP10 [u₁, c 2, c 3, c 4, c 5, c 1, c 0, c 7, c 6, u₂] rfl ?_ ?_
        · simp [hne_c, hc_ne_w u₁ hu1, (hc_ne_w u₂ hu2 _).symm, hu12]
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨h2, hc_adj 2, hc_adj 3, hc_adj 4, h15.symm, (hc_adj 0).symm, (hc_adj 7).symm, (hc_adj 6).symm, h6.symm⟩
      have hkill37_04 : ∀ (u₁ u₂ : V), u₁ ∉ C' → u₂ ∉ C' → u₁ ≠ u₂ →
          G.Adj u₁ (c 0) → G.Adj u₂ (c 4) → G.Adj (c 3) (c 7) → False := by
        intro u₁ u₂ hu1 hu2 hu12 h0 h4 h37
        refine hkillP10 [u₁, c 0, c 1, c 2, c 3, c 7, c 6, c 5, c 4, u₂] rfl ?_ ?_
        · simp [hne_c, hc_ne_w u₁ hu1, (hc_ne_w u₂ hu2 _).symm, hu12]
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨h0, hc_adj 0, hc_adj 1, hc_adj 2, h37, (hc_adj 6).symm, (hc_adj 5).symm, (hc_adj 4).symm, h4.symm⟩
      have hkill37_26 : ∀ (u₁ u₂ : V), u₁ ∉ C' → u₂ ∉ C' → u₁ ≠ u₂ →
          G.Adj u₁ (c 2) → G.Adj u₂ (c 6) → G.Adj (c 3) (c 7) → False := by
        intro u₁ u₂ hu1 hu2 hu12 h2 h6 h37
        refine hkillP10 [u₁, c 2, c 1, c 0, c 7, c 3, c 4, c 5, c 6, u₂] rfl ?_ ?_
        · simp [hne_c, hc_ne_w u₁ hu1, (hc_ne_w u₂ hu2 _).symm, hu12]
        · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨h2, (hc_adj 1).symm, (hc_adj 0).symm, (hc_adj 7).symm, h37.symm, hc_adj 3, hc_adj 4, hc_adj 5, h6.symm⟩
      rcases hhit with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨hkill15_04 w₁ w₂ hw1 hw2 hw12 (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2,
               hkill37_04 w₁ w₂ hw1 hw2 hw12 (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2⟩
      · exact ⟨hkill15_04 w₂ w₁ hw2 hw1 hw12.symm (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2,
               hkill37_04 w₂ w₁ hw2 hw1 hw12.symm (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2⟩
      · exact ⟨hkill15_26 w₁ w₂ hw1 hw2 hw12 (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2,
               hkill37_26 w₁ w₂ hw1 hw2 hw12 (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2⟩
      · exact ⟨hkill15_26 w₂ w₁ hw2 hw1 hw12.symm (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2,
               hkill37_26 w₂ w₁ hw2 hw1 hw12.symm (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2⟩
    · -- `I'.card = 1`: `Sw w₀` hits BOTH of `{0, 4}` or BOTH of `{2, 6}`!
      have hhit := cf_fin8_even_pair_hit (Sw w₀) (Sw w₀) hw0_even hw0_even
        (by rw [hSw_card w₀ hw0']; exact hmin3 w₀) (by rw [hSw_card w₀ hw0']; exact hmin3 w₀)
      rcases hhit with ⟨h0, h4⟩ | ⟨h4, h0⟩ | ⟨h2, h6⟩ | ⟨h6, h2⟩
      all_goals
        first
        | (have a0 := (Finset.mem_filter.mp h0).2; have a4 := (Finset.mem_filter.mp h4).2
           refine ⟨fun h15 => ?_, fun h37 => ?_⟩
           · refine hkillC9 [w₀, c 0, c 7, c 6, c 5, c 1, c 2, c 3, c 4] (by simp) ?_ ?_ a4.symm
             · simp [hne_c, hc_ne_w w₀ hw0']
             · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
               exact ⟨a0, (hc_adj 7).symm, (hc_adj 6).symm, (hc_adj 5).symm, h15.symm, hc_adj 1, hc_adj 2, hc_adj 3⟩
           · refine hkillC9 [w₀, c 0, c 1, c 2, c 3, c 7, c 6, c 5, c 4] (by simp) ?_ ?_ a4.symm
             · simp [hne_c, hc_ne_w w₀ hw0']
             · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
               exact ⟨a0, hc_adj 0, hc_adj 1, hc_adj 2, h37, (hc_adj 6).symm, (hc_adj 5).symm, (hc_adj 4).symm⟩)
        | (have a2 := (Finset.mem_filter.mp h2).2; have a6 := (Finset.mem_filter.mp h6).2
           refine ⟨fun h15 => ?_, fun h37 => ?_⟩
           · refine hkillC9 [w₀, c 2, c 3, c 4, c 5, c 1, c 0, c 7, c 6] (by simp) ?_ ?_ a6.symm
             · simp [hne_c, hc_ne_w w₀ hw0']
             · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
               exact ⟨a2, hc_adj 2, hc_adj 3, hc_adj 4, h15.symm, (hc_adj 0).symm, (hc_adj 7).symm, (hc_adj 6).symm⟩
           · refine hkillC9 [w₀, c 2, c 1, c 0, c 7, c 3, c 4, c 5, c 6] (by simp) ?_ ?_ a6.symm
             · simp [hne_c, hc_ne_w w₀ hw0']
             · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
               exact ⟨a2, (hc_adj 1).symm, (hc_adj 0).symm, (hc_adj 7).symm, h37.symm, hc_adj 3, hc_adj 4, hc_adj 5⟩)
  -- Step 7: Partition `univ = A ∪ B` with `A = {c 0, c 2, c 4, c 6}`, `B = {c 1, c 3, c 5, c 7} ∪ I'` (`B` independent)!
  let A : Finset V := {c 0, c 2, c 4, c 6}
  let B₀ : Finset V := {c 1, c 3, c 5, c 7}
  let B : Finset V := B₀ ∪ I'
  have hA4 : A.card = 4 := by
    simp only [A]
    rw [Finset.card_insert_of_notMem (by simp [hne_c]),
        Finset.card_insert_of_notMem (by simp [hne_c]), Finset.card_pair (hne_c 4 6 (by decide))]
  have hB04 : B₀.card = 4 := by
    simp only [B₀]
    rw [Finset.card_insert_of_notMem (by simp [hne_c]),
        Finset.card_insert_of_notMem (by simp [hne_c]), Finset.card_pair (hne_c 5 7 (by decide))]
  have hdisjAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun x hxA hxB => ?_
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases Finset.mem_union.mp hxB with hxB0 | hxI'
    · simp only [B₀, Finset.mem_insert, Finset.mem_singleton] at hxB0
      rcases hxA with rfl | rfl | rfl | rfl <;> rcases hxB0 with h | h | h | h <;> exact (by cases hc_inj h)
    · have hnotC : x ∉ C' := fun h => (Finset.mem_sdiff.mp hxI').2 (List.mem_toFinset.mpr h)
      rcases hxA with rfl | rfl | rfl | rfl <;> exact hnotC (List.getElem_mem _)
  have hdisjB0I : Disjoint B₀ I' := Finset.disjoint_left.mpr fun x hxB0 hxI' => by
    have hnotC : x ∉ C' := fun h => (Finset.mem_sdiff.mp hxI').2 (List.mem_toFinset.mpr h)
    simp only [B₀, Finset.mem_insert, Finset.mem_singleton] at hxB0
    rcases hxB0 with rfl | rfl | rfl | rfl <;> exact hnotC (List.getElem_mem _)
  have hcovAB : A ∪ B = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true, Finset.mem_union, B, I', Finset.mem_sdiff, List.mem_toFinset]
    by_cases hxC' : x ∈ C'
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxC'
      have hj : ∀ j : Fin 8, c j ∈ A ∨ c j ∈ B₀ := fun j => by fin_cases j <;> simp [A, B₀]
      rcases hj ⟨idx, by omega⟩ with hA | hB0
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB0)
    · exact Or.inr (Or.inr ⟨trivial, hxC'⟩)
  have hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxB0 | hxI' <;> rcases Finset.mem_union.mp hy with hyB0 | hyI'
    · simp only [B₀, Finset.mem_insert, Finset.mem_singleton] at hxB0 hyB0
      rcases hxB0 with rfl | rfl | rfl | rfl <;> rcases hyB0 with rfl | rfl | rfl | rfl
      · exact G.loopless.irrefl _ hxy
      · exact htri (c 1) (c 2) (c 3) ⟨hc_adj 1, hc_adj 2, hxy.symm⟩
      · exact hn15_37.1 hxy
      · exact htri (c 7) (c 0) (c 1) ⟨hc_adj 7, hc_adj 0, hxy⟩
      · exact htri (c 1) (c 2) (c 3) ⟨hc_adj 1, hc_adj 2, hxy⟩
      · exact G.loopless.irrefl _ hxy
      · exact htri (c 3) (c 4) (c 5) ⟨hc_adj 3, hc_adj 4, hxy.symm⟩
      · exact hn15_37.2 hxy
      · exact hn15_37.1 hxy.symm
      · exact htri (c 3) (c 4) (c 5) ⟨hc_adj 3, hc_adj 4, hxy⟩
      · exact G.loopless.irrefl _ hxy
      · exact htri (c 5) (c 6) (c 7) ⟨hc_adj 5, hc_adj 6, hxy.symm⟩
      · exact htri (c 7) (c 0) (c 1) ⟨hc_adj 7, hc_adj 0, hxy.symm⟩
      · exact hn15_37.2 hxy.symm
      · exact htri (c 5) (c 6) (c 7) ⟨hc_adj 5, hc_adj 6, hxy⟩
      · exact G.loopless.irrefl _ hxy
    · have hy_notC : y ∉ C' := fun h => (Finset.mem_sdiff.mp hyI').2 (List.mem_toFinset.mpr h)
      simp only [B₀, Finset.mem_insert, Finset.mem_singleton] at hxB0
      rcases hxB0 with rfl | rfl | rfl | rfl
      · exact (by decide : (1 : Fin 8) ∉ ({0, 2, 4, 6} : Finset (Fin 8))) (hall_even y hy_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩))
      · exact (by decide : (3 : Fin 8) ∉ ({0, 2, 4, 6} : Finset (Fin 8))) (hall_even y hy_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩))
      · exact (by decide : (5 : Fin 8) ∉ ({0, 2, 4, 6} : Finset (Fin 8))) (hall_even y hy_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩))
      · exact (by decide : (7 : Fin 8) ∉ ({0, 2, 4, 6} : Finset (Fin 8))) (hall_even y hy_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩))
    · have hx_notC : x ∉ C' := fun h => (Finset.mem_sdiff.mp hxI').2 (List.mem_toFinset.mpr h)
      simp only [B₀, Finset.mem_insert, Finset.mem_singleton] at hyB0
      rcases hyB0 with rfl | rfl | rfl | rfl
      · exact (by decide : (1 : Fin 8) ∉ ({0, 2, 4, 6} : Finset (Fin 8))) (hall_even x hx_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩))
      · exact (by decide : (3 : Fin 8) ∉ ({0, 2, 4, 6} : Finset (Fin 8))) (hall_even x hx_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩))
      · exact (by decide : (5 : Fin 8) ∉ ({0, 2, 4, 6} : Finset (Fin 8))) (hall_even x hx_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩))
      · exact (by decide : (7 : Fin 8) ∉ ({0, 2, 4, 6} : Finset (Fin 8))) (hall_even x hx_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩))
    · have hx_notC : x ∉ C := fun h => (Finset.mem_sdiff.mp hxI').2 (List.mem_toFinset.mpr ((hC'mem x).mpr h))
      have hy_notC : y ∉ C := fun h => (Finset.mem_sdiff.mp hyI').2 (List.mem_toFinset.mpr ((hC'mem y).mpr h))
      exact hI_ind x y hx_notC hy_notC hxy
  -- Degree-sum sparsity forces `B.card = 5`, `∀ b ∈ B, deg_A(b) = 3`, `A` independent, `∀ a ∈ A, 3 ≤ deg_B(a)`!
  have hB_degA : ∀ b ∈ B, (A.filter (G.Adj b)).card = (Finset.univ.filter (G.Adj b)).card := by
    intro b hb; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hbx
      have hxAB : x ∈ A ∪ B := hcovAB.symm ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact ⟨hxA, hbx⟩
      · exact (hB_ind b hb x hxB hbx).elim
  have hA_split : ∀ a ∈ A, (Finset.univ.filter (G.Adj a)).card =
      (A.filter (G.Adj a)).card + (B.filter (G.Adj a)).card := by
    intro a _
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjAB)]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hxAB : x ∈ A ∪ B := hcovAB.symm ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · simp [hxA]
    · simp [hxB]
  have hdouble_AB : ∑ a ∈ A, (B.filter (G.Adj a)).card = ∑ b ∈ B, (A.filter (G.Adj b)).card := by
    calc ∑ a ∈ A, (B.filter (G.Adj a)).card
        = ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := Finset.sum_congr rfl fun a _ => by rw [Finset.card_filter]
      _ = ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ B, ∑ a ∈ A, if G.Adj b a then 1 else 0 :=
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
            by_cases h : G.Adj a b
            · simp [h, h.symm]
            · have h' : ¬G.Adj b a := fun hba => h hba.symm
              simp [h, h']
      _ = ∑ b ∈ B, (A.filter (G.Adj b)).card := Finset.sum_congr rfl fun b _ => by rw [← Finset.card_filter]
  have hcard_univ : (Finset.univ : Finset V).card = 4 + B.card := by
    rw [← hcovAB, Finset.card_union_of_disjoint hdisjAB, hA4]
  have hB_ge5 : 5 ≤ B.card := by
    rw [show B.card = B₀.card + I'.card from Finset.card_union_of_disjoint hdisjB0I, hB04]
    have hIpos : 1 ≤ I'.card := Finset.card_pos.mpr ⟨w₀, hw0I'⟩
    omega
  have hsum_univ : ∑ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj v)).card =
      (∑ a ∈ A, (A.filter (G.Adj a)).card) + 2 * (∑ b ∈ B, (A.filter (G.Adj b)).card) := by
    have hsplit_u : ∑ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj v)).card =
        ∑ v ∈ A ∪ B, (Finset.univ.filter (G.Adj v)).card := by rw [hcovAB]
    rw [hsplit_u, Finset.sum_union hdisjAB, Finset.sum_congr rfl hA_split, Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun b hb => (hB_degA b hb).symm), hdouble_AB]; omega
  have hsp := hdegSum_le Finset.univ (by rw [Finset.card_univ]; exact hcard2)
  have hBsum_ge : 3 * B.card ≤ ∑ b ∈ B, (A.filter (G.Adj b)).card := by
    calc 3 * B.card = ∑ _ ∈ B, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ b ∈ B, (A.filter (G.Adj b)).card :=
          Finset.sum_le_sum fun b hb => by rw [hB_degA b hb]; exact hmin3 b
  rw [hsum_univ, hcard_univ] at hsp
  have hB5 : B.card = 5 := by omega
  have hBsum15 : ∑ b ∈ B, (A.filter (G.Adj b)).card = 15 := by omega
  have hAsum0 : ∑ a ∈ A, (A.filter (G.Adj a)).card = 0 := by omega
  have hB3 : ∀ b ∈ B, (A.filter (G.Adj b)).card = 3 := by
    intro b hb
    have hge3 : 3 ≤ (A.filter (G.Adj b)).card := by rw [hB_degA b hb]; exact hmin3 b
    by_contra hne
    have hge4 : 4 ≤ (A.filter (G.Adj b)).card := by omega
    have hrest : 3 * (B.erase b).card ≤ ∑ x ∈ B.erase b, (A.filter (G.Adj x)).card := by
      calc 3 * (B.erase b).card = ∑ _ ∈ B.erase b, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ B.erase b, (A.filter (G.Adj x)).card :=
            Finset.sum_le_sum fun x hx => by rw [hB_degA x (Finset.mem_of_mem_erase hx)]; exact hmin3 x
    have hsplit := Finset.add_sum_erase B (fun x => (A.filter (G.Adj x)).card) hb
    rw [Finset.card_erase_of_mem hb, hB5] at hrest
    omega
  have hA3 : ∀ a ∈ A, 3 ≤ (B.filter (G.Adj a)).card := by
    intro a ha
    have hA0 : (A.filter (G.Adj a)).card = 0 :=
      (Finset.sum_eq_zero_iff.mp hAsum0) a ha
    have h3 : 3 ≤ (Finset.univ.filter (G.Adj a)).card := hmin3 a
    have hspA := hA_split a ha
    omega
  exact cf_bipartite_4_5_supereulerian M A B hdisjAB hcovAB hA4 hB5 hB3 hA3

/-- **Collapsible Reduction Theorem for `P₁₀`-Free 3-Edge-Connected Multigraphs**:
every finite nonempty 3-edge-connected multigraph with no 10-vertex simple path is supereulerian!
(Uniformly resolves ALL intermediate connectivities `κ ∈ {4, 5, 6}` of WOWII #199!) -/
private lemma cf_supereulerian_of_3edgeConn_no_P10_aux (n : ℕ) :
    ∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (M : MGraph V E), Fintype.card V = n → Nonempty V → M.Is3EdgeConn → M.NoSimplePath 10 →
      M.Supereulerian := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V E _ _ _ _ M hcard hne h3 hnoP10
    classical
    by_cases h1 : n ≤ 1
    · -- Base case: `|V| = 1`, trivial with `S = ∅`!
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨∅, ⟨fun u v => by rw [Subsingleton.elim u v]⟩, fun v => by rw [MGraph.degIn_empty]; exact ⟨0, rfl⟩⟩
    · have hcard2 : 2 ≤ Fintype.card V := by omega
      by_cases hcol : ∃ K : Finset V, 2 ≤ K.card ∧ M.IsCollapsible K
      · -- Contraction step!
        obtain ⟨K, hK2, hKcol⟩ := hcol
        have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
        have hKconn : ((M.induced K).toSimpleGraph Finset.univ).Connected := by
          obtain ⟨S_K, hSKconn, _⟩ := hKcol ∅ ⟨0, rfl⟩
          exact hSKconn.mono (MGraph.toSimpleGraph_mono (M.induced K) (Finset.subset_univ S_K))
        have hcard_lt : Fintype.card (Option {x : V // x ∉ K}) < n := by
          have h1 : Fintype.card {x : V // x ∉ K} = (Finset.univ \ K).card := by
            rw [Fintype.card_subtype]
            congr 1; ext x; simp
          rw [Fintype.card_option, h1, Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ]
          have hKle : K.card ≤ Fintype.card V := Finset.card_le_univ K
          omega
        have hsup' : (M.contract K).Supereulerian :=
          ih (Fintype.card (Option {x : V // x ∉ K})) hcard_lt (M.contract K) rfl ⟨none⟩
            (cf_is3EdgeConn_contract M hKne h3) (cf_noSimplePath_contract M hKconn hnoP10)
        exact cf_supereulerian_of_contract_collapsible M hKcol hsup'
      · -- Reduced case: no collapsible `K` of size `≥ 2`!
        push Not at hcol
        let G := M.toSimpleGraph Finset.univ
        obtain ⟨_, htri, hmin3, hdegSum_le⟩ := cf_reduced_props M hcard2 h3 hcol
        have h2conn := cf_two_connected_of_3edgeConn_no_P10 M hcard2 h3 hnoP10 hcol
        -- Pick a longest simple cycle `C` in `G` (`6 ≤ C.length`)!
        obtain ⟨C₀, hC0cyc, hC0_6⟩ := cf_exists_cycle_ge_six G htri hmin3
        let Good (k : ℕ) : Prop := ∃ C : List V, IsSimpleCycle G C ∧ C.length = k
        have hbound : ∀ k, Good k → k ≤ Fintype.card V := by
          rintro k ⟨C, hC, rfl⟩
          calc C.length = C.toFinset.card := (List.toFinset_card_of_nodup hC.2.1).symm
            _ ≤ Fintype.card V := Finset.card_le_univ _
        let NSet : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter Good
        have hNne : NSet.Nonempty := ⟨C₀.length, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := hbound C₀.length ⟨C₀, hC0cyc, rfl⟩; omega), C₀, hC0cyc, rfl⟩⟩
        obtain ⟨Lmax, hLmax_mem, hLmax⟩ := Finset.exists_max_image NSet id hNne
        obtain ⟨_, C, hCcyc, hClen⟩ := Finset.mem_filter.mp hLmax_mem
        have hmax : ∀ C' : List V, IsSimpleCycle G C' → C'.length ≤ C.length := by
          intro C' hC'
          have hmem : C'.length ∈ NSet := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by have := hbound C'.length ⟨C', hC', rfl⟩; omega), C', hC', rfl⟩
          have hle := hLmax C'.length hmem
          dsimp at hle; omega
        have hC6 : 6 ≤ C.length := by have := hmax C₀ hC0cyc; omega
        by_cases hspan : C.length = Fintype.card V
        · exact cf_supereulerian_of_hamCycle M hCcyc hspan
        · -- `C` is non-spanning, so `∃ w ∉ C`, forcing `C.length ≤ 8`!
          have hClt : C.length < Fintype.card V := by
            have := hbound C.length ⟨C, hCcyc, rfl⟩; omega
          have hI_ne : ∃ w : V, w ∉ C := by
            have hne_sdiff : (Finset.univ \ C.toFinset).Nonempty := by
              rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                  Finset.card_univ, List.toFinset_card_of_nodup hCcyc.2.1]; omega
            obtain ⟨w, hw⟩ := hne_sdiff
            exact ⟨w, fun h => (Finset.mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)⟩
          -- Connectedness yields an edge from some `w ∉ C` to some `C[k]`, giving a path of length `C.length + 1 < 10`!
          have hC_le8 : C.length ≤ 8 := by
            obtain ⟨w₀, hw0⟩ := hI_ne
            have hCne : C ≠ [] := fun h => by simp [h] at hC6
            have hGconn : G.Connected := by
              refine ⟨fun u v => ?_⟩
              by_contra hnr
              let Comp : Finset V := Finset.univ.filter fun x => G.Reachable u x
              have hcut3 := h3 Comp ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩
                (fun h => hnr (Finset.mem_filter.mp (h ▸ Finset.mem_univ v)).2)
              obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < M.cutSize Comp)
              have hadj : G.Adj (M.end₁ e) (M.end₂ e) := ⟨e, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
              rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.trans hadj.reachable⟩)
              · exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.trans hadj.symm.reachable⟩)
            obtain ⟨walk⟩ := hGconn w₀ (C.head hCne)
            have hex_edge : ∀ {a b : V} (q : G.Walk a b), a ∉ C → b ∈ C →
                ∃ x y : V, G.Adj x y ∧ x ∉ C ∧ y ∈ C := by
              intro a b q; induction q with
              | nil => intro ha hb; exact (ha hb).elim
              | @cons a d b hadj _ ih =>
                intro ha hb
                by_cases hd : d ∈ C
                · exact ⟨a, d, hadj, ha, hd⟩
                · exact ih hd hb
            obtain ⟨x, y, hxy, hxC, hyC⟩ := hex_edge walk hw0 (List.head_mem hCne)
            obtain ⟨k, hk, hCk⟩ := List.getElem_of_mem hyC
            let Crot := C.drop k ++ C.take k
            have hCrot_cyc := cf_cycle_rotate hCcyc k hk
            have hCrot_len : Crot.length = C.length := by
              simp only [Crot, List.length_append, List.length_drop, List.length_take]; omega
            have hCrot_ne : Crot ≠ [] := fun h => by simp [h] at hCrot_len; omega
            have hCrot_mem : ∀ z, z ∈ Crot ↔ z ∈ C := fun z =>
              (List.perm_append_comm.trans (by rw [List.take_append_drop])).mem_iff
            have hCrot_head : Crot.head hCrot_ne = y := by
              rw [List.head_eq_getElem_zero hCrot_ne]; dsimp only [Crot]
              rw [List.getElem_append_left (by simp; omega)]; simp [hCk]
            have hPnd : (x :: Crot).Nodup :=
              List.nodup_cons.mpr ⟨fun h => hxC ((hCrot_mem x).mp h), hCrot_cyc.2.1⟩
            have hPch : (x :: Crot).IsChain G.Adj := by
              cases hCeq : Crot with
              | nil => exact (hCrot_ne hCeq).elim
              | cons c0 ct =>
                have hc0 : c0 = y := by simpa [hCeq] using hCrot_head
                exact List.isChain_cons_cons.mpr ⟨hc0.symm ▸ hxy, hCeq ▸ cf_cycle_isChain hCrot_cyc⟩
            have hlt10 := hnoP10 (x :: Crot) hPnd hPch
            simp only [List.length_cons, hCrot_len] at hlt10
            omega
          -- Dispatch `C.length ∈ {6, 7, 8}`!
          by_cases hL6 : C.length = 6
          · have hI_ind := cf_indep_compl_of_L_le_7 G htri hmin3 h2conn hCcyc hmax (Or.inl hL6)
            exact (cf_no_longest_cycle_6 G htri hmin3 hdegSum_le hCcyc hmax hL6 hI_ne hI_ind).elim
          · by_cases hL7 : C.length = 7
            · have hI_ind := cf_indep_compl_of_L_le_7 G htri hmin3 h2conn hCcyc hmax (Or.inr hL7)
              exact (cf_no_longest_cycle_7 G htri hmin3 hCcyc hmax hL7 hI_ne hI_ind).elim
            · have hL8 : C.length = 8 := by omega
              exact cf_supereulerian_of_longest_cycle_8 M hcard2 h3 hnoP10 hcol hCcyc hmax hL8 hI_ne

private lemma cf_supereulerian_of_3edgeConn_no_P10 {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (hne : Nonempty V) (h3 : M.Is3EdgeConn) (hnoP10 : M.NoSimplePath 10) :
    M.Supereulerian :=
  cf_supereulerian_of_3edgeConn_no_P10_aux (Fintype.card V) M rfl hne h3 hnoP10

/-! ### Section 6: Complete All-`κ` Claw-Free Resolution of WOWII #199 -/

private lemma cf_isP5Free_of_isPkFree5 {α : Type*} {G : SimpleGraph α} (h5 : IsPkFree G 5) :
    IsP5Free G := by
  intro v₀ v₁ v₂ v₃ v₄ h01 h12 h23 h34 hn02 hn03 hn04 hn13 hn14 hn24
  by_contra hne
  push Not at hne
  obtain ⟨h02, h03, h04, h13, h14, h24⟩ := hne
  let f : Fin 5 → α := fun k => match k.1 with
    | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | _ => v₄
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    all_goals first
      | rfl | exact (h01.ne hij).elim | exact (h01.ne hij.symm).elim
      | exact (h12.ne hij).elim | exact (h12.ne hij.symm).elim
      | exact (h23.ne hij).elim | exact (h23.ne hij.symm).elim
      | exact (h34.ne hij).elim | exact (h34.ne hij.symm).elim
      | exact (h02 hij).elim | exact (h02 hij.symm).elim
      | exact (h03 hij).elim | exact (h03 hij.symm).elim
      | exact (h04 hij).elim | exact (h04 hij.symm).elim
      | exact (h13 hij).elim | exact (h13 hij.symm).elim
      | exact (h14 hij).elim | exact (h14 hij.symm).elim
      | exact (h24 hij).elim | exact (h24 hij.symm).elim
  refine h5 f hfinj fun i j => ?_
  fin_cases i <;> fin_cases j <;> dsimp [f]
  all_goals first
    | exact ⟨fun h => (G.loopless.irrefl _ h).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun _ => by decide, fun _ => h01⟩
    | exact ⟨fun _ => by decide, fun _ => h01.symm⟩
    | exact ⟨fun _ => by decide, fun _ => h12⟩
    | exact ⟨fun _ => by decide, fun _ => h12.symm⟩
    | exact ⟨fun _ => by decide, fun _ => h23⟩
    | exact ⟨fun _ => by decide, fun _ => h23.symm⟩
    | exact ⟨fun _ => by decide, fun _ => h34⟩
    | exact ⟨fun _ => by decide, fun _ => h34.symm⟩
    | exact ⟨fun h => (hn02 h).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun h => (hn02 h.symm).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun h => (hn03 h).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun h => (hn03 h.symm).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun h => (hn04 h).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun h => (hn04 h.symm).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun h => (hn13 h).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun h => (hn13 h.symm).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun h => (hn14 h).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun h => (hn14 h.symm).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun h => (hn24 h).elim, fun h => by exfalso; revert h; decide⟩
    | exact ⟨fun h => (hn24 h.symm).elim, fun h => by exfalso; revert h; decide⟩

/-- **Complete All-`κ` Claw-Free Hamiltonicity for WOWII Conjecture 199**:
every 2-connected claw-free finite simple graph `G` with `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`
is Hamiltonian!
- `κ = 2`: `{K_{1,3}, P₅}`-free Hamiltonicity (`clawFree_p5Free_isHamiltonian`).
- `κ = 3`: `{K_{1,3}, P₆}`-free Hamiltonicity (`wow199_k3_clawFree_isHamiltonian`).
- `κ ∈ {4, 5, 6}`: Ryjáček closure + core multigraph `F₂` + collapsible reduction of `P₁₀`-free
  3-edge-connected multigraphs (`cf_supereulerian_of_3edgeConn_no_P10`).
- `κ ≥ 7`: unconditional Zhan–Ryjáček Hamiltonicity (`clawFree_sevenConnected_isHamiltonian`). -/
theorem wow199_clawFree_isHamiltonian
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hclaw : IsClawFree G) :
    G.IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) h2
  by_cases hk2 : vertexConnectivity G = 2
  · have hp5 : IsP5Free G := cf_isP5Free_of_isPkFree5 (isPkFree_of_tree_le (G := G) (m := 5) (by omega))
    exact clawFree_p5Free_isHamiltonian G hcard h2 hclaw hp5
  · by_cases hk3 : vertexConnectivity G = 3
    · exact wow199_k3_clawFree_isHamiltonian G hk3 hκ hclaw
    · by_cases hk7 : 7 ≤ vertexConnectivity G
      · exact clawFree_sevenConnected_isHamiltonian G hk7 hclaw
      · -- `κ ∈ {4, 5, 6}`: `4 ≤ κ(G)` and `tree(G) ≤ κ(G) + 2 ≤ 8 < 9`, so `IsPkFree G 9`!
        have h4 : 4 ≤ vertexConnectivity G := by omega
        have hp9 : IsPkFree G 9 := isPkFree_of_tree_le (G := G) (m := 9) (by omega)
        have hmain : ∀ m : ℕ, ∀ H : SimpleGraph α, missingPairs H = m →
            4 ≤ vertexConnectivity H → IsClawFree H → IsPkFree H 9 → H.IsHamiltonian := by
          intro m
          induction m using Nat.strongRecOn with
          | ind m ih =>
            intro H hm h4H hclawH hp9H
            by_cases hex : ∃ v : α, IsEligible H v
            · obtain ⟨v, hconn, hnc⟩ := hex
              have hlt : missingPairs (localComplete H v) < m := hm ▸ missingPairs_localComplete_lt hnc
              have hham' : (localComplete H v).IsHamiltonian :=
                ih _ hlt (localComplete H v) rfl
                  (le_trans h4H (vertexConnectivity_localComplete H v))
                  (isClawFree_localComplete v hclawH)
                  (isPkFree_localComplete v hp9H)
              exact isHamiltonian_of_localComplete hcard hclawH hconn hham'
            · push Not at hex
              by_cases hstar : ∃ w : Finset α ⊕ α, ∀ u : α, (cf_rootMGraph H hclawH hex).inc u w
              · exact cf_isHamiltonian_of_rootStar hcard hclawH hex hstar
              · push Not at hstar
                let C := cf_buildCoreF2 H hclawH hex 4 (le_refl 4) h4H hstar
                have hneV : Nonempty C.V₂ := Fintype.card_pos_iff.mp (by have := C.card_ge_two; omega)
                have h3edge : C.M.Is3EdgeConn := fun A hAne hAuniv => (C.cut_ge A).1 hAne hAuniv
                have hnoP10 : C.M.NoSimplePath 10 := C.no_path 9 hp9H
                have hsup : C.M.Supereulerian := cf_supereulerian_of_3edgeConn_no_P10 C.M hneV h3edge hnoP10
                exact C.lift_ham hsup
        exact hmain (missingPairs G) G rfl h4 hclaw hp9

/-- **Complete Resolution of WOWII Conjecture 199 for ALL Claw-Free Graphs (All `κ ≥ 1`)**:
every finite connected nontrivial claw-free simple graph `G` satisfying
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` has a Hamiltonian path! -/
theorem wow199_clawFree_complete
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hclaw : IsClawFree G) :
    HasHamiltonianPath G := by
  by_cases h2 : 2 ≤ vertexConnectivity G
  · have hcard : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) h2
    obtain ⟨a, p, hp⟩ := (wow199_clawFree_isHamiltonian G h2 hκ hclaw) (by omega)
    exact ⟨p.snd, a, p.tail, hp.isHamiltonian_tail⟩
  · have h1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
    exact largestInducedTreeSize_le_three_traceable G hconn (by omega)

end WOW199
