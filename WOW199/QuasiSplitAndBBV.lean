/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import WOW199.Defs
public import WOW199.UniversalToughness
public import WOW199.SplitTraceable
public import WOW199.SplitComplete
public import WOW199.UniversalPlotkinAndBlowup
public import WOW199.NonCliquePlotkinSharpness

/-!
# All-`κ` Quasi-Split Matching-Deleted Clique Resolution & Generalized BBV Impossibility

This module establishes two unconditional all-`κ` theorems beyond split graphs for Written on the
Wall II Conjecture 199 (`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`):

1. **Quasi-Split Matching-Deleted Clique All-`κ` Resolution**
   (`quasiSplit_matching_wow199_complete` and `quasiSplit_matching_high_deg_wow199_complete`):
   Let `G` be a finite simple connected nontrivial graph satisfying
   `largestInducedTreeSize G - 2 ≤ vertexConnectivity G` with a partition `V(G) = S ⊔ I` where:
   - `I` is an independent set,
   - `G[S]` is a **matching-deleted clique** (`K_{|S|} - M` for an arbitrary matching `M`,
     allowing `α(G[S]) = 2` and non-chordal induced `C₄`s), and
   - `disjNonAdjPairs G S = 0` (every non-adjacent pair in `S` shares a common neighbor in `I`;
     automatically satisfied whenever every `x ∈ S` satisfies `|I| < 2 * |N_I(x)|`).
   Then **`HasHamiltonianPath G`** for **all `κ(G) ≥ 1`**!
   *Proof*: Completing `S` to a clique produces a connected split graph `G_cl = (S, I)` with
   `largestInducedTreeSize G_cl ≤ largestInducedTreeSize G` (using the common neighbor `w ∈ I` of
   any non-edge in `S` to lift double-stars to induced `P₃`-double-stars in `G`) and
   `κ(G) ≤ κ(G_cl)`. Hence `split_wow199_complete` gives a Hamiltonian path `P` of `G_cl`.
   Splitting `P` at its `S`–`S` edges and applying matching-deleted clique path re-chaining,
   common-neighbor vertex insertion, and segment reversal converts `P` unconditionally into a
   Hamiltonian path of `G`.

2. **Generalized Bauer–Broersma–Veldman Impossibility Theorem**
   (`not_wow199_of_generalized_BBV`):
   For **every `κ(G) ≥ 3`**, no finite connected graph `G` with
   `largestInducedTreeSize G - 2 ≤ vertexConnectivity G` can admit a generalized BBV structure:
   a separator core `T` of size `ℓ` and `m ≥ 2 * ℓ + 3` pairwise-disjoint nonempty interiors
   `M_1, ..., M_m` disjoint from `T`, each having at most 2 external attachment vertices `{x_i, y_i}`
   outside `⋃_j M_j`, where each `M_i` is either non-clique or has a cut-vertex `u_i ∈ M_i`
   separating `M_i \ {u_i}` from `{x_i, y_i}`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Part 1: Quasi-Split Matching-Deleted Clique All-`κ` Resolution -/

section QuasiSplitMatching

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Turning `S` into a clique produces the split clique-completion `G_cl` of `G`. -/
private def qsb_cliqueCompletion (G : SimpleGraph α) (S : Finset α) : SimpleGraph α where
  Adj a b := G.Adj a b ∨ (a ∈ S ∧ b ∈ S ∧ a ≠ b)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm)
    (fun ⟨h1, h2, hne⟩ => Or.inr ⟨h2, h1, hne.symm⟩)⟩
  loopless := ⟨fun a h => h.elim (G.loopless.irrefl a) (fun ⟨_, _, hne⟩ => hne rfl)⟩

omit [Fintype α] [DecidableEq α] in
private lemma qsb_le_cliqueCompletion (G : SimpleGraph α) (S : Finset α) :
    G ≤ qsb_cliqueCompletion G S := fun _ _ h => Or.inl h

private lemma qsb_cliqueCompletion_isSplit {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α)) :
    IsSplitGraph (qsb_cliqueCompletion G S) S I where
  disjoint := hdisj
  union_eq := hcov
  clique := fun _ ha _ hb hab => Or.inr ⟨ha, hb, hab⟩
  indep := fun a ha b hb hab hadj => by
    rcases hadj with hG | ⟨haS, _, _⟩
    · exact hIind ha hb hab hG
    · exact Finset.disjoint_left.mp hdisj haS ha

/-- In a `(S, I)` partition with `I` independent, `disjNonAdjPairs G S = 0` is equivalent to every
non-adjacent distinct pair in `S` sharing a common neighbor in `I`. -/
private lemma qsb_common_nb_of_disjNonAdjPairs_zero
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
  have hv₁I : v₁.1 ∈ I := by
    have hvUI : v₁.1 ∈ S ∪ I := hcov.symm ▸ Finset.mem_univ v₁.1
    exact (Finset.mem_union.mp hvUI).resolve_left v₁.2
  have hv_eq : v₁ = v₂ := by
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hv₁c.trans hv₂c.symm)
    cases w with
    | nil => rfl
    | @cons _ z _ hvz _ =>
      have hzI : z.1 ∈ I := by
        have hzUI : z.1 ∈ S ∪ I := hcov.symm ▸ Finset.mem_univ z.1
        exact (Finset.mem_union.mp hzUI).resolve_left z.2
      exact (hIind hv₁I hzI (G.ne_of_adj hvz) hvz).elim
  exact ⟨v₁.1, hv₁I, hxv₁, hv_eq ▸ hyv₂⟩

omit [Fintype α] [DecidableEq α] in
/-- No induced tree can contain a triangle. -/
private lemma qsb_not_isTree_of_triangle {H : SimpleGraph α} {T : Finset α}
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

/-- **Tree-Size Non-Increase under Clique Completion**:
If every non-adjacent distinct pair in `S` shares a common neighbor in `I` (`disjNonAdjPairs = 0`),
then `largestInducedTreeSize (qsb_cliqueCompletion G S) ≤ largestInducedTreeSize G`! -/
private lemma qsb_cliqueCompletion_tree_le [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α))
    (hcommon : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → ∃ w ∈ I, G.Adj x w ∧ G.Adj y w) :
    largestInducedTreeSize (qsb_cliqueCompletion G S) ≤ largestInducedTreeSize G := by
  classical
  let Gc := qsb_cliqueCompletion G S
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
    exact qsb_not_isTree_of_triangle hT (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
      (Finset.mem_inter.mp hc').1
      (Or.inr ⟨(Finset.mem_inter.mp ha).2, (Finset.mem_inter.mp hb).2, hab⟩)
      (Or.inr ⟨(Finset.mem_inter.mp hb).2, (Finset.mem_inter.mp hc').2, hcb.symm⟩)
      (Or.inr ⟨(Finset.mem_inter.mp hc').2, (Finset.mem_inter.mp ha).2, hca⟩)
  by_cases hTS0 : TS.card = 0
  · -- `T ⊆ I` is independent in `Gc`; connectedness forces `T.card ≤ 1 ≤ largestInducedTreeSize G`.
    have hT_le1 : T.card ≤ 1 := by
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
    · -- `Gc.induce T = G.induce T` since `T` has at most 1 vertex in `S`.
      have heq : Gc.induce (T : Set α) = G.induce (T : Set α) := by
        ext a b
        change (G.Adj a.1 b.1 ∨ (a.1 ∈ S ∧ b.1 ∈ S ∧ a.1 ≠ b.1)) ↔ G.Adj a.1 b.1
        refine ⟨fun h => h.resolve_right (fun ⟨haS, hbS, hab⟩ => ?_), Or.inl⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hTS1
        have ha_eq : a.1 = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr ⟨a.2, haS⟩)
        have hb_eq : b.1 = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr ⟨b.2, hbS⟩)
        exact hab (ha_eq.trans hb_eq.symm)
      rw [heq] at hT
      exact card_le_largestInducedTreeSize hT
    · -- `TS.card = 2`: say `TS = {x, y}` (`x ≠ y`).
      have hTS2 : TS.card = 2 := by omega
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
      · -- `¬G.Adj x y`: insert their common neighbor `w ∈ I` to form an induced tree in `G`!
        obtain ⟨w, hwI, hxw, hyw⟩ := hcommon x hxS y hyS hxy hGxy
        have hno_both : ∀ u ∈ TI, ¬(G.Adj x u ∧ G.Adj y u) := by
          intro u hu ⟨hxu, hyu⟩
          exact qsb_not_isTree_of_triangle hT hxT hyT (Finset.mem_inter.mp hu).1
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

/-! #### Part 1B: Matching-Deleted Clique Path Re-Chaining & Common-Neighbor Insertion -/

omit [Fintype α] [DecidableEq α] in
private lemma qsb_isChain_append {G : SimpleGraph α} {L₁ L₂ : List α}
    (h1 : L₁.IsChain G.Adj) (h2 : L₂.IsChain G.Adj)
    (hlink : ∀ (h1ne : L₁ ≠ []) (h2ne : L₂ ≠ []), G.Adj (L₁.getLast h1ne) (L₂.head h2ne)) :
    (L₁ ++ L₂).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨h1, h2, fun a ha b hb => ?_⟩
  have h1ne : L₁ ≠ [] := List.ne_nil_of_mem (List.mem_of_getLast? ha)
  have h2ne : L₂ ≠ [] := by cases L₂ with | nil => simp at hb | cons _ _ => exact List.cons_ne_nil _ _
  rw [Option.mem_def, List.getLast?_eq_some_getLast h1ne] at ha
  rw [Option.mem_def, List.head?_eq_some_head h2ne] at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb]
  exact hlink h1ne h2ne

omit [Fintype α] [DecidableEq α] in
private lemma qsb_isChain_reverse {G : SimpleGraph α} {L : List α}
    (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ h => h.symm)

/-- **Common-Neighbor Insertion Lemma**:
Given a `Nodup` `G.Adj`-chain `Q` containing `w ∈ I` and not containing `v ∈ S`, where `v` is
adjacent to `w` and to every vertex of `S \ {v, partner}`, we can insert `v` into `Q` next to `w`! -/
private lemma qsb_insert_common_nb
    {G : SimpleGraph α} {S I : Finset α}
    (hcov : S ∪ I = Finset.univ) (hIind : G.IsIndepSet (I : Set α))
    (hmatch : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬G.Adj x y → G.Adj x z)
    {Q : List α} (hQnd : Q.Nodup) (hQch : Q.IsChain G.Adj)
    {v partner w : α} (hvS : v ∈ S) (hvNQ : v ∉ Q)
    (hpS : partner ∈ S) (hvp : v ≠ partner) (hnvp : ¬G.Adj v partner)
    (hwI : w ∈ I) (hwQ : w ∈ Q) (hvw : G.Adj v w) :
    ∃ Q' : List α, Q'.Nodup ∧ Q'.IsChain G.Adj ∧ ∀ x, x ∈ Q' ↔ x = v ∨ x ∈ Q := by
  obtain ⟨Q₁, Q₂, hQeq⟩ := List.append_of_mem hwQ
  subst hQeq
  have hQ1nd : Q₁.Nodup := (List.nodup_append.mp hQnd).1
  have hQ2nd : Q₂.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hQnd).2.1).2
  have hwNQ2 : w ∉ Q₂ := (List.nodup_cons.mp (List.nodup_append.mp hQnd).2.1).1
  have hdisj12 : ∀ a ∈ Q₁, ∀ b ∈ w :: Q₂, a ≠ b := (List.nodup_append.mp hQnd).2.2
  have hvNQ1 : v ∉ Q₁ := fun h => hvNQ (List.mem_append_left _ h)
  have hvNQ2 : v ∉ Q₂ := fun h => hvNQ (List.mem_append_right _ (List.mem_cons_of_mem w h))
  have hvw_ne : v ≠ w := hvw.ne
  have hQ1ch : Q₁.IsChain G.Adj := (List.isChain_append.mp hQch).1
  have hwQ2ch : (w :: Q₂).IsChain G.Adj := (List.isChain_append.mp hQch).2.1
  have hQ2ch : Q₂.IsChain G.Adj := (List.isChain_cons.mp hwQ2ch).2
  cases hQ1 : Q₁ with
  | nil =>
    refine ⟨v :: w :: Q₂, List.nodup_cons.mpr ⟨by simp [hvw_ne, hvNQ2], by simpa [hQ1] using hQnd⟩,
      List.isChain_cons_cons.mpr ⟨hvw, hwQ2ch⟩, fun x => by simp⟩
  | cons a t =>
    cases hQ2 : Q₂ with
    | nil =>
      have hQ1ne : a :: t ≠ [] := List.cons_ne_nil a t
      have hch' : ((a :: t ++ [w]) ++ [v]).IsChain G.Adj := by
        refine qsb_isChain_append (hQ1 ▸ hQ2 ▸ hQch) (List.isChain_singleton v) (fun hne _ => ?_)
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil w []), List.getLast_singleton,
          List.head_singleton]
        exact hvw.symm
      have hnd' : ((a :: t ++ [w]) ++ [v]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hQ1 ▸ hQ2 ▸ hQnd, List.nodup_singleton v, fun z hz _ hb => ?_⟩
        rw [List.mem_singleton.mp hb]; exact fun h => (hQ1 ▸ hQ2 ▸ hvNQ) (h ▸ hz)
      exact ⟨(a :: t ++ [w]) ++ [v], hnd', hch', fun x => by simp; tauto⟩
    | cons b s =>
      have hQ1ne : a :: t ≠ [] := List.cons_ne_nil a t
      have hQ2ne : b :: s ≠ [] := List.cons_ne_nil b s
      let x := (a :: t).getLast hQ1ne
      have hxQ1 : x ∈ a :: t := List.getLast_mem hQ1ne
      have hxw : G.Adj x w := by
        have hstep := (List.isChain_append.mp (hQ1 ▸ hQch)).2.2
        exact hstep x (by rw [Option.mem_def, List.getLast?_eq_some_getLast hQ1ne]) w (by simp)
      have hwb : G.Adj w b := (List.isChain_cons_cons.mp (hQ2 ▸ hwQ2ch)).1
      have hxS : x ∈ S := (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ x)).resolve_right
        (fun hxI => hIind hxI hwI hxw.ne hxw)
      have hbS : b ∈ S := (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ b)).resolve_right
        (fun hbI => hIind hwI hbI hwb.ne hwb)
      have hxb_ne : x ≠ b := hdisj12 x (hQ1 ▸ hxQ1) b (by rw [hQ2]; simp)
      have hxv_ne : x ≠ v := fun h => hvNQ1 (hQ1 ▸ h ▸ hxQ1)
      have hbv_ne : b ≠ v := fun h => hvNQ2 (hQ2 ▸ h ▸ List.mem_cons_self)
      by_cases hxp : x ≠ partner
      · -- Insert `v` between `x` and `w`!
        have hxv : G.Adj x v := (hmatch v hvS partner hpS x hxS hvp hxv_ne.symm hxp.symm hnvp).symm
        let Q' := (a :: t) ++ (v :: w :: b :: s)
        have hvNs : v ∉ s := fun h => hvNQ2 (hQ2 ▸ List.mem_cons_of_mem b h)
        have hnd' : Q'.Nodup := by
          rw [List.nodup_append]
          refine ⟨hQ1 ▸ hQ1nd, List.nodup_cons.mpr ⟨by simp [hvw_ne, hbv_ne.symm, hvNs],
            List.nodup_cons.mpr ⟨hQ2 ▸ hwNQ2, hQ2 ▸ hQ2nd⟩⟩, fun p hp q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact fun h => hvNQ1 (hQ1 ▸ h ▸ hp)
          · exact hdisj12 p (hQ1 ▸ hp) q (hQ2 ▸ hq')
        have hch' : Q'.IsChain G.Adj := by
          refine qsb_isChain_append (hQ1 ▸ hQ1ch)
            (List.isChain_cons_cons.mpr ⟨hvw, hQ2 ▸ hwQ2ch⟩) (fun _ _ => ?_)
          exact hxv
        exact ⟨Q', hnd', hch', fun z => by simp [Q']; tauto⟩
      · -- `x = partner`, so `b ≠ partner`: insert `v` between `w` and `b`!
        have hbp : b ≠ partner := fun h => hxb_ne (by push Not at hxp; exact hxp.trans h.symm)
        have hvb : G.Adj v b := hmatch v hvS partner hpS b hbS hvp hbv_ne.symm hbp.symm hnvp
        let Q' := ((a :: t) ++ [w]) ++ (v :: b :: s)
        have hnd' : Q'.Nodup := by
          rw [List.nodup_append]
          refine ⟨List.nodup_append.mpr ⟨hQ1 ▸ hQ1nd, List.nodup_singleton w, fun p hp q hq => by
            rw [List.mem_singleton.mp hq]; exact hdisj12 p (hQ1 ▸ hp) w List.mem_cons_self⟩,
            List.nodup_cons.mpr ⟨hQ2 ▸ hvNQ2, hQ2 ▸ hQ2nd⟩, fun p hp q hq => ?_⟩
          rcases List.mem_append.mp hp with hp1 | hpw
          · rcases List.mem_cons.mp hq with rfl | hq2
            · exact fun h => hvNQ1 (hQ1 ▸ h ▸ hp1)
            · exact hdisj12 p (hQ1 ▸ hp1) q (List.mem_cons_of_mem w (hQ2 ▸ hq2))
          · rw [List.mem_singleton.mp hpw]
            rcases List.mem_cons.mp hq with rfl | hq2
            · exact hvw_ne.symm
            · exact fun h => hwNQ2 (hQ2 ▸ h ▸ hq2)
        have hch' : Q'.IsChain G.Adj := by
          have hL : ((a :: t) ++ [w]).IsChain G.Adj :=
            qsb_isChain_append (hQ1 ▸ hQ1ch) (List.isChain_singleton w) (fun _ _ => hxw)
          refine qsb_isChain_append hL (List.isChain_cons_cons.mpr ⟨hvb, hQ2 ▸ hQ2ch⟩) (fun hne _ => ?_)
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil w []), List.getLast_singleton,
            List.head_cons]
          exact hvw.symm
        exact ⟨Q', hnd', hch', fun z => by simp [Q']; tauto⟩

/-- Split a list `L` at every consecutive pair of vertices in `S`. -/
private def qsb_splitParts (S : Finset α) : List α → List (List α)
  | [] => []
  | [a] => [[a]]
  | a :: b :: rest =>
    match qsb_splitParts S (b :: rest) with
    | [] => [[a]]
    | c :: cs => if a ∈ S ∧ b ∈ S then [a] :: c :: cs else (a :: c) :: cs

omit [Fintype α] in
private lemma qsb_splitParts_cons (S : Finset α) (a : α) :
    ∀ t : List α, ∃ ct cs, qsb_splitParts S (a :: t) = (a :: ct) :: cs
  | [] => ⟨[], [], rfl⟩
  | b :: rest => by
    obtain ⟨ct', cs', hrec⟩ := qsb_splitParts_cons S b rest
    simp only [qsb_splitParts, hrec]
    split_ifs
    · exact ⟨[], (b :: ct') :: cs', rfl⟩
    · exact ⟨b :: ct', cs', rfl⟩

omit [Fintype α] in
private lemma qsb_splitParts_spec (G : SimpleGraph α) (S : Finset α) :
    ∀ L : List α, L.IsChain (qsb_cliqueCompletion G S).Adj →
      (qsb_splitParts S L).flatten = L ∧
      (∀ p ∈ qsb_splitParts S L, p ≠ []) ∧
      (∀ p ∈ qsb_splitParts S L, p.IsChain G.Adj) ∧
      (qsb_splitParts S L).IsChain
        (fun p q => ∀ (hp : p ≠ []) (hq : q ≠ []), p.getLast hp ∈ S ∧ q.head hq ∈ S)
  | [], _ => ⟨rfl, fun _ h => by simp [qsb_splitParts] at h,
      fun _ h => by simp [qsb_splitParts] at h, List.isChain_nil⟩
  | [a], _ => ⟨by simp [qsb_splitParts], fun p hp => by simp [qsb_splitParts] at hp; subst hp; simp,
      fun p hp => by simp [qsb_splitParts] at hp; subst hp; exact List.isChain_singleton a,
      List.isChain_singleton [a]⟩
  | a :: b :: rest, hLch => by
    obtain ⟨hab, hbr⟩ := List.isChain_cons_cons.mp hLch
    obtain ⟨ct, cs, hrec⟩ := qsb_splitParts_cons S b rest
    obtain ⟨hflat, hne, hch, hparts⟩ := qsb_splitParts_spec G S (b :: rest) hbr
    rw [hrec] at hflat hne hch hparts
    simp only [qsb_splitParts, hrec]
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

omit [Fintype α] [DecidableEq α] in
private lemma qsb_nodup_append_of_mem_eq {A A' B : List α}
    (hAB : (A ++ B).Nodup) (hA' : A'.Nodup) (hmem : ∀ x, x ∈ A' ↔ x ∈ A) :
    (A' ++ B).Nodup := by
  rw [List.nodup_append] at hAB ⊢
  exact ⟨hA', hAB.2.1, fun a ha b hb => hAB.2.2 a ((hmem a).mp ha) b hb⟩

omit [Fintype α] [DecidableEq α] in
private lemma qsb_nodup_append_right_of_mem_eq {A B B' : List α}
    (hAB : (A ++ B).Nodup) (hB' : B'.Nodup) (hmem : ∀ x, x ∈ B' ↔ x ∈ B) :
    (A ++ B').Nodup := by
  rw [List.nodup_append] at hAB ⊢
  exact ⟨hAB.1, hB', fun a ha b hb => hAB.2.2 a ha b ((hmem b).mp hb)⟩

omit [Fintype α] [DecidableEq α] in
private lemma qsb_chain_S2s {G : SimpleGraph α} {S : Finset α}
    (hmatch : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬G.Adj x y → G.Adj x z) :
    ∀ (S2s : List (List α)) (Q : List α) (hQne : Q ≠ []),
      (Q ++ S2s.flatten).Nodup →
      Q.IsChain G.Adj →
      Q.head hQne ∈ S → Q.getLast hQne ∈ S → Q.head hQne ≠ Q.getLast hQne →
      (∀ p ∈ S2s, p ≠ [] ∧ p.IsChain G.Adj ∧
        ∀ hp : p ≠ [], p.head hp ∈ S ∧ p.getLast hp ∈ S ∧ p.head hp ≠ p.getLast hp) →
      ∃ Q' : List α, ∃ hQ'ne : Q' ≠ [],
        Q'.Nodup ∧ Q'.IsChain G.Adj ∧
        Q'.head hQ'ne ∈ S ∧ Q'.getLast hQ'ne ∈ S ∧ Q'.head hQ'ne ≠ Q'.getLast hQ'ne ∧
        ∀ x, x ∈ Q' ↔ x ∈ Q ∨ x ∈ S2s.flatten
  | [], Q, hQne, hnd, hQch, hQh, hQl, hQhl, _ =>
    ⟨Q, hQne, by simpa using hnd, hQch, hQh, hQl, hQhl, fun x => by simp⟩
  | R :: rest, Q, hQne, hnd, hQch, hQh, hQl, _, hS2 => by
    obtain ⟨hRne, hRch, hRend⟩ := hS2 R List.mem_cons_self
    obtain ⟨hRh, hRl, hRhl⟩ := hRend hRne
    have hnd_assoc : ((Q ++ R) ++ rest.flatten).Nodup := by
      simpa [List.flatten_cons, List.append_assoc] using hnd
    have hQRnd : (Q ++ R).Nodup := (List.nodup_append.mp hnd_assoc).1
    have hdisjQR : ∀ a ∈ Q, ∀ b ∈ R, a ≠ b := (List.nodup_append.mp hQRnd).2.2
    have hQnd : Q.Nodup := (List.nodup_append.mp hQRnd).1
    have hRnd : R.Nodup := (List.nodup_append.mp hQRnd).2.1
    have hS2_rest : ∀ p ∈ rest, p ≠ [] ∧ p.IsChain G.Adj ∧
        ∀ hp : p ≠ [], p.head hp ∈ S ∧ p.getLast hp ∈ S ∧ p.head hp ≠ p.getLast hp :=
      fun p hp => hS2 p (List.mem_cons_of_mem R hp)
    by_cases hadj : G.Adj (Q.getLast hQne) (R.head hRne)
    · let Q₁ := Q ++ R
      have hQ₁ne : Q₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hQne R
      have hQ₁ch : Q₁.IsChain G.Adj := qsb_isChain_append hQch hRch (fun _ _ => hadj)
      have hQ₁h : Q₁.head hQ₁ne = Q.head hQne := List.head_append_of_ne_nil hQne
      have hQ₁l : Q₁.getLast hQ₁ne = R.getLast hRne := List.getLast_append_of_ne_nil _ hRne
      have hQ₁hl : Q₁.head hQ₁ne ≠ Q₁.getLast hQ₁ne := by
        rw [hQ₁h, hQ₁l]
        exact hdisjQR _ (List.head_mem hQne) _ (List.getLast_mem hRne)
      obtain ⟨Q', hQ'ne, hQ'nd, hQ'ch, hQ'h, hQ'l, hQ'hl, hQ'mem⟩ :=
        qsb_chain_S2s hmatch rest Q₁ hQ₁ne hnd_assoc hQ₁ch (hQ₁h ▸ hQh) (hQ₁l ▸ hRl) hQ₁hl hS2_rest
      exact ⟨Q', hQ'ne, hQ'nd, hQ'ch, hQ'h, hQ'l, hQ'hl, fun x => by
        rw [hQ'mem]; simp only [Q₁, List.mem_append, List.flatten_cons]; tauto⟩
    · have hne1 : Q.getLast hQne ≠ R.head hRne :=
        hdisjQR _ (List.getLast_mem hQne) _ (List.head_mem hRne)
      have hne2 : Q.getLast hQne ≠ R.getLast hRne :=
        hdisjQR _ (List.getLast_mem hQne) _ (List.getLast_mem hRne)
      have hadj2 : G.Adj (Q.getLast hQne) (R.getLast hRne) :=
        hmatch _ hQl _ hRh _ hRl hne1 hne2 hRhl hadj
      let Q₁ := Q ++ R.reverse
      have hQ₁ne : Q₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hQne R.reverse
      have hRrev_ne : R.reverse ≠ [] := by simpa using hRne
      have hQ₁nd : Q₁.Nodup :=
        qsb_nodup_append_right_of_mem_eq hQRnd (List.nodup_reverse.mpr hRnd) (fun x => List.mem_reverse)
      have hnd1 : (Q₁ ++ rest.flatten).Nodup :=
        qsb_nodup_append_of_mem_eq hnd_assoc hQ₁nd (fun x => by simp [Q₁])
      have hQ₁ch : Q₁.IsChain G.Adj := by
        refine qsb_isChain_append hQch (qsb_isChain_reverse hRch) (fun _ _ => ?_)
        rw [List.head_reverse]; exact hadj2
      have hQ₁h : Q₁.head hQ₁ne = Q.head hQne := List.head_append_of_ne_nil hQne
      have hQ₁l : Q₁.getLast hQ₁ne = R.head hRne := by
        rw [List.getLast_append_of_ne_nil _ hRrev_ne, List.getLast_reverse]
      have hQ₁hl : Q₁.head hQ₁ne ≠ Q₁.getLast hQ₁ne := by
        rw [hQ₁h, hQ₁l]
        exact hdisjQR _ (List.head_mem hQne) _ (List.head_mem hRne)
      obtain ⟨Q', hQ'ne, hQ'nd, hQ'ch, hQ'h, hQ'l, hQ'hl, hQ'mem⟩ :=
        qsb_chain_S2s hmatch rest Q₁ hQ₁ne hnd1 hQ₁ch (hQ₁h ▸ hQh) (hQ₁l ▸ hRh) hQ₁hl hS2_rest
      exact ⟨Q', hQ'ne, hQ'nd, hQ'ch, hQ'h, hQ'l, hQ'hl, fun x => by
        rw [hQ'mem]; simp only [Q₁, List.mem_append, List.mem_reverse, List.flatten_cons]; tauto⟩

omit [Fintype α] [DecidableEq α] in
private lemma qsb_absorb_S1s {G : SimpleGraph α} {S : Finset α}
    (hmatch : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬G.Adj x y → G.Adj x z) :
    ∀ (S1s : List α) (Q : List α) (hQne : Q ≠ []),
      (S1s ++ Q).Nodup →
      Q.IsChain G.Adj →
      Q.head hQne ∈ S → Q.getLast hQne ∈ S → Q.head hQne ≠ Q.getLast hQne →
      (∀ v ∈ S1s, v ∈ S) →
      ∃ Q' : List α, ∃ hQ'ne : Q' ≠ [],
        Q'.Nodup ∧ Q'.IsChain G.Adj ∧
        Q'.head hQ'ne ∈ S ∧ Q'.getLast hQ'ne ∈ S ∧ Q'.head hQ'ne ≠ Q'.getLast hQ'ne ∧
        ∀ x, x ∈ Q' ↔ x ∈ S1s ∨ x ∈ Q
  | [], Q, hQne, hnd, hQch, hQh, hQl, hQhl, _ =>
    ⟨Q, hQne, by simpa using hnd, hQch, hQh, hQl, hQhl, fun x => by simp⟩
  | v :: vs, Q, hQne, hnd, hQch, hQh, hQl, hQhl, hS1 => by
    have hvS : v ∈ S := hS1 v List.mem_cons_self
    have hvsS : ∀ u ∈ vs, u ∈ S := fun u hu => hS1 u (List.mem_cons_of_mem v hu)
    have hvN : v ∉ vs ++ Q := (List.nodup_cons.mp hnd).1
    have hnd_rest : (vs ++ Q).Nodup := (List.nodup_cons.mp hnd).2
    have hvNQ : v ∉ Q := fun h => hvN (List.mem_append_right vs h)
    have hvNvs : v ∉ vs := fun h => hvN (List.mem_append_left Q h)
    have hQnd : Q.Nodup := (List.nodup_append.mp hnd_rest).2.1
    have hv_ne_h : v ≠ Q.head hQne := fun h => hvNQ (h ▸ List.head_mem hQne)
    have hv_ne_l : v ≠ Q.getLast hQne := fun h => hvNQ (h ▸ List.getLast_mem hQne)
    by_cases hadj : G.Adj v (Q.head hQne)
    · let Q₁ := v :: Q
      have hQ₁ne : Q₁ ≠ [] := List.cons_ne_nil v Q
      have hQ₁nd : Q₁.Nodup := List.nodup_cons.mpr ⟨hvNQ, hQnd⟩
      have hnd1 : (vs ++ Q₁).Nodup := by
        rw [List.nodup_append] at hnd_rest ⊢
        refine ⟨hnd_rest.1, hQ₁nd, fun a ha b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hbQ
        · exact fun h => hvNvs (h ▸ ha)
        · exact hnd_rest.2.2 a ha b hbQ
      have hQ₁ch : Q₁.IsChain G.Adj := by
        dsimp only [Q₁]
        cases hQ : Q with
        | nil => exact (hQne hQ).elim
        | cons a t =>
          refine List.isChain_cons_cons.mpr ⟨?_, hQ ▸ hQch⟩
          simpa [hQ] using hadj
      have hQ₁h : Q₁.head hQ₁ne = v := rfl
      have hQ₁l : Q₁.getLast hQ₁ne = Q.getLast hQne := List.getLast_cons hQne
      obtain ⟨Q', hQ'ne, hQ'nd, hQ'ch, hQ'h, hQ'l, hQ'hl, hQ'mem⟩ :=
        qsb_absorb_S1s hmatch vs Q₁ hQ₁ne hnd1 hQ₁ch (hQ₁h ▸ hvS) (hQ₁l ▸ hQl)
          (by rw [hQ₁h, hQ₁l]; exact hv_ne_l) hvsS
      exact ⟨Q', hQ'ne, hQ'nd, hQ'ch, hQ'h, hQ'l, hQ'hl, fun x => by
        rw [hQ'mem]; simp only [Q₁, List.mem_cons]; tauto⟩
    · have hadj2 : G.Adj v (Q.getLast hQne) :=
        hmatch v hvS _ hQh _ hQl hv_ne_h hv_ne_l hQhl hadj
      let Q₁ := Q ++ [v]
      have hQ₁ne : Q₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hQne [v]
      have hQ₁nd : Q₁.Nodup := List.nodup_append.mpr
        ⟨hQnd, List.nodup_singleton v, fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact fun h => hvNQ (h ▸ ha)⟩
      have hnd1 : (vs ++ Q₁).Nodup := by
        rw [List.nodup_append] at hnd_rest ⊢
        refine ⟨hnd_rest.1, hQ₁nd, fun a ha b hb => ?_⟩
        rcases List.mem_append.mp hb with hbQ | hbv
        · exact hnd_rest.2.2 a ha b hbQ
        · rw [List.mem_singleton.mp hbv]; exact fun h => hvNvs (h ▸ ha)
      have hQ₁ch : Q₁.IsChain G.Adj :=
        qsb_isChain_append hQch (List.isChain_singleton v) (fun _ _ => by
          rw [List.head_singleton]; exact hadj2.symm)
      have hQ₁h : Q₁.head hQ₁ne = Q.head hQne := List.head_append_of_ne_nil hQne
      have hQ₁l : Q₁.getLast hQ₁ne = v := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v []), List.getLast_singleton]
      obtain ⟨Q', hQ'ne, hQ'nd, hQ'ch, hQ'h, hQ'l, hQ'hl, hQ'mem⟩ :=
        qsb_absorb_S1s hmatch vs Q₁ hQ₁ne hnd1 hQ₁ch (hQ₁h ▸ hQh) (hQ₁l ▸ hvS)
          (by rw [hQ₁h, hQ₁l]; exact hv_ne_h.symm) hvsS
      exact ⟨Q', hQ'ne, hQ'nd, hQ'ch, hQ'h, hQ'l, hQ'hl, fun x => by
        rw [hQ'mem]; simp only [Q₁, List.mem_append, List.mem_cons]; tauto⟩

omit [Fintype α] [DecidableEq α] in
private lemma qsb_attach_two_SI {G : SimpleGraph α} {S : Finset α}
    (hmatch : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬G.Adj x y → G.Adj x z)
    {Q T₁ T₂ : List α} (hQne : Q ≠ []) (hT₁ne : T₁ ≠ []) (hT₂ne : T₂ ≠ [])
    (hnd : (T₁ ++ Q ++ T₂).Nodup)
    (hQch : Q.IsChain G.Adj) (hT₁ch : T₁.IsChain G.Adj) (hT₂ch : T₂.IsChain G.Adj)
    (hQh : Q.head hQne ∈ S) (hQl : Q.getLast hQne ∈ S) (hQhl : Q.head hQne ≠ Q.getLast hQne)
    (hT₁l : T₁.getLast hT₁ne ∈ S) (hT₂l : T₂.getLast hT₂ne ∈ S) :
    ∃ R : List α, R.Nodup ∧ R.IsChain G.Adj ∧ ∀ x, x ∈ R ↔ x ∈ T₁ ∨ x ∈ Q ∨ x ∈ T₂ := by
  have hT1Q_nd : (T₁ ++ Q).Nodup := (List.nodup_append.mp hnd).1
  have hT2_nd : T₂.Nodup := (List.nodup_append.mp hnd).2.1
  have hQ_nd : Q.Nodup := (List.nodup_append.mp hT1Q_nd).2.1
  have hdisj_T1_Q : ∀ x ∈ T₁, ∀ y ∈ Q, x ≠ y := (List.nodup_append.mp hT1Q_nd).2.2
  have hdisj_T1Q_T2 : ∀ x ∈ T₁ ++ Q, ∀ y ∈ T₂, x ≠ y := (List.nodup_append.mp hnd).2.2
  let a := Q.head hQne
  let b := Q.getLast hQne
  let r₁ := T₁.getLast hT₁ne
  let l₂ := T₂.getLast hT₂ne
  have hr1a : r₁ ≠ a := hdisj_T1_Q r₁ (List.getLast_mem hT₁ne) a (List.head_mem hQne)
  have hr1b : r₁ ≠ b := hdisj_T1_Q r₁ (List.getLast_mem hT₁ne) b (List.getLast_mem hQne)
  have hr1l2 : r₁ ≠ l₂ :=
    hdisj_T1Q_T2 r₁ (List.mem_append_left Q (List.getLast_mem hT₁ne)) l₂ (List.getLast_mem hT₂ne)
  have hal2 : a ≠ l₂ :=
    hdisj_T1Q_T2 a (List.mem_append_right T₁ (List.head_mem hQne)) l₂ (List.getLast_mem hT₂ne)
  have hbl2 : b ≠ l₂ :=
    hdisj_T1Q_T2 b (List.mem_append_right T₁ (List.getLast_mem hQne)) l₂ (List.getLast_mem hT₂ne)
  by_cases h1 : G.Adj r₁ a ∧ G.Adj b l₂
  · refine ⟨(T₁ ++ Q) ++ T₂.reverse, ?_, ?_, fun x => by simp⟩
    · exact qsb_nodup_append_right_of_mem_eq hnd (List.nodup_reverse.mpr hT2_nd) (fun _ => List.mem_reverse)
    · have h12 : (T₁ ++ Q).IsChain G.Adj := qsb_isChain_append hT₁ch hQch (fun _ _ => h1.1)
      refine qsb_isChain_append h12 (qsb_isChain_reverse hT₂ch) (fun _ _ => ?_)
      rw [List.getLast_append_of_ne_nil _ hQne, List.head_reverse]
      exact h1.2
  · have h2 : G.Adj r₁ b ∧ G.Adj a l₂ := by
      by_cases hra : G.Adj r₁ a
      · have hnbl2 : ¬G.Adj b l₂ := fun h => h1 ⟨hra, h⟩
        exact ⟨(hmatch b hQl l₂ hT₂l r₁ hT₁l hbl2 hr1b.symm hr1l2.symm hnbl2).symm,
          (hmatch l₂ hT₂l b hQl a hQh hbl2.symm hal2.symm hQhl.symm (fun h => hnbl2 h.symm)).symm⟩
      · exact ⟨hmatch r₁ hT₁l a hQh b hQl hr1a hr1b hQhl hra,
          hmatch a hQh r₁ hT₁l l₂ hT₂l hr1a.symm hal2 hr1l2 (fun h => hra h.symm)⟩
    have hQrev_ne : Q.reverse ≠ [] := by simpa using hQne
    have hT1Qr_nd : (T₁ ++ Q.reverse).Nodup :=
      qsb_nodup_append_right_of_mem_eq hT1Q_nd (List.nodup_reverse.mpr hQ_nd) (fun _ => List.mem_reverse)
    have hnd' : ((T₁ ++ Q.reverse) ++ T₂.reverse).Nodup :=
      qsb_nodup_append_right_of_mem_eq
        (qsb_nodup_append_of_mem_eq hnd hT1Qr_nd (fun x => by simp))
        (List.nodup_reverse.mpr hT2_nd) (fun _ => List.mem_reverse)
    refine ⟨(T₁ ++ Q.reverse) ++ T₂.reverse, hnd', ?_, fun x => by simp⟩
    have h12 : (T₁ ++ Q.reverse).IsChain G.Adj := by
      refine qsb_isChain_append hT₁ch (qsb_isChain_reverse hQch) (fun _ _ => ?_)
      rw [List.head_reverse]; exact h2.1
    refine qsb_isChain_append h12 (qsb_isChain_reverse hT₂ch) (fun _ _ => ?_)
    rw [List.getLast_append_of_ne_nil _ hQrev_ne, List.getLast_reverse, List.head_reverse]
    exact h2.2

private lemma qsb_case_200_aux {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ) (hIind : G.IsIndepSet (I : Set α))
    (hmatch : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬G.Adj x y → G.Adj x z)
    {T₁ T₂ : List α} (hT₁ne : T₁ ≠ []) (hT₂ne : T₂ ≠ [])
    (hnd : (T₁ ++ T₂).Nodup)
    (hT₁ch : T₁.IsChain G.Adj) (hT₂ch : T₂.IsChain G.Adj)
    (hT₁l : T₁.getLast hT₁ne ∈ S) (hT₂l : T₂.getLast hT₂ne ∈ S)
    (hnadj : ¬G.Adj (T₁.getLast hT₁ne) (T₂.getLast hT₂ne))
    {w : α} (hwI : w ∈ I) (hwT₁ : w ∈ T₁)
    (hl2w : G.Adj (T₂.getLast hT₂ne) w) :
    ∃ R : List α, R.Nodup ∧ R.IsChain G.Adj ∧ ∀ x, x ∈ R ↔ x ∈ T₁ ∨ x ∈ T₂ := by
  obtain ⟨A, B, hT₁eq⟩ := List.append_of_mem hwT₁
  have hT₁nd : T₁.Nodup := (List.nodup_append.mp hnd).1
  have hT₂nd : T₂.Nodup := (List.nodup_append.mp hnd).2.1
  have hdisj12 : ∀ a ∈ T₁, ∀ b ∈ T₂, a ≠ b := (List.nodup_append.mp hnd).2.2
  have hT₁ne' : A ++ w :: B ≠ [] := hT₁eq ▸ hT₁ne
  let r₁ := T₁.getLast hT₁ne
  let l₂ := T₂.getLast hT₂ne
  have hr1_eq : (A ++ w :: B).getLast hT₁ne' = r₁ := by simp [r₁, hT₁eq]
  have hBne : B ≠ [] := by
    intro hB0
    have hlast_w : r₁ = w := by
      rw [← hr1_eq]
      simp [hB0]
    exact Finset.disjoint_left.mp hdisj hT₁l (show r₁ ∈ I from hlast_w ▸ hwI)
  have hBlast : B.getLast hBne = r₁ := by
    rw [← hr1_eq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil w B), List.getLast_cons hBne]
  have hT₁ch' : (A ++ w :: B).IsChain G.Adj := hT₁eq ▸ hT₁ch
  have hT₁nd' : (A ++ w :: B).Nodup := hT₁eq ▸ hT₁nd
  have hAch : A.IsChain G.Adj := (List.isChain_append.mp hT₁ch').1
  have hwBch : (w :: B).IsChain G.Adj := (List.isChain_append.mp hT₁ch').2.1
  have hBch : B.IsChain G.Adj := (List.isChain_cons.mp hwBch).2
  have hwBhead : G.Adj w (B.head hBne) := by
    rcases List.exists_cons_of_ne_nil hBne with ⟨b, bs, hB⟩
    subst hB
    exact (List.isChain_cons_cons.mp hwBch).1
  cases hA : A with
  | nil =>
    have hT₁wB : T₁ = w :: B := by simpa [hA] using hT₁eq
    have hT₁rev_ne : T₁.reverse ≠ [] := by simpa using hT₁ne
    have hnd' : (T₁.reverse ++ T₂.reverse).Nodup :=
      qsb_nodup_append_right_of_mem_eq
        (qsb_nodup_append_of_mem_eq hnd (List.nodup_reverse.mpr hT₁nd) (fun _ => List.mem_reverse))
        (List.nodup_reverse.mpr hT₂nd) (fun _ => List.mem_reverse)
    refine ⟨T₁.reverse ++ T₂.reverse, hnd', ?_, fun x => by simp⟩
    refine qsb_isChain_append (qsb_isChain_reverse hT₁ch) (qsb_isChain_reverse hT₂ch) (fun _ _ => ?_)
    rw [List.getLast_reverse, List.head_reverse]
    have hhead_w : T₁.head hT₁ne = w := by simp [hT₁wB]
    rw [hhead_w]; exact hl2w.symm
  | cons a atail =>
    have hAne : a :: atail ≠ [] := List.cons_ne_nil a atail
    let x := (a :: atail).getLast hAne
    have hxA : x ∈ a :: atail := List.getLast_mem hAne
    have hxw : G.Adj x w := by
      have hstep := (List.isChain_append.mp (hA ▸ hT₁ch')).2.2
      exact hstep x (by rw [Option.mem_def, List.getLast?_eq_some_getLast hAne]) w (by simp)
    have hxS : x ∈ S := (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ x)).resolve_right
      (fun hxI => hIind hxI hwI hxw.ne hxw)
    have hAnd : (a :: atail).Nodup := (List.nodup_append.mp (hA ▸ hT₁nd')).1
    have hwBnd : (w :: B).Nodup := (List.nodup_append.mp (hA ▸ hT₁nd')).2.1
    have hBnd : B.Nodup := (List.nodup_cons.mp hwBnd).2
    have hwNB : w ∉ B := (List.nodup_cons.mp hwBnd).1
    have hdisjAB : ∀ p ∈ a :: atail, ∀ q ∈ w :: B, p ≠ q := (List.nodup_append.mp (hA ▸ hT₁nd')).2.2
    have hxr1 : x ≠ r₁ := by
      rw [← hBlast]
      exact hdisjAB x hxA (B.getLast hBne) (List.mem_cons_of_mem w (List.getLast_mem hBne))
    have hxl2 : x ≠ l₂ := by
      have hxT₁ : x ∈ T₁ := by rw [hT₁eq, hA]; exact List.mem_append_left _ hxA
      exact hdisj12 x hxT₁ l₂ (List.getLast_mem hT₂ne)
    have hr1l2 : r₁ ≠ l₂ := hdisj12 r₁ (List.getLast_mem hT₁ne) l₂ (List.getLast_mem hT₂ne)
    have hxr1_adj : G.Adj x r₁ :=
      (hmatch r₁ hT₁l l₂ hT₂l x hxS hr1l2 hxr1.symm hxl2.symm hnadj).symm
    let L₁ := (a :: atail) ++ B.reverse ++ [w]
    have hL₁nd : L₁.Nodup := by
      have h1 : ((a :: atail) ++ B.reverse).Nodup := by
        rw [List.nodup_append]
        refine ⟨hAnd, List.nodup_reverse.mpr hBnd, fun p hp q hq =>
          hdisjAB p hp q (List.mem_cons_of_mem w (List.mem_reverse.mp hq))⟩
      rw [List.nodup_append]
      refine ⟨h1, List.nodup_singleton w, fun p hp q hq => ?_⟩
      rw [List.mem_singleton.mp hq]
      rcases List.mem_append.mp hp with hpA | hpB
      · exact hdisjAB p hpA w List.mem_cons_self
      · exact fun h => hwNB (h ▸ List.mem_reverse.mp hpB)
    have hL₁mem : ∀ z, z ∈ L₁ ↔ z ∈ T₁ := by
      intro z; rw [hT₁eq, hA]; simp [L₁]; tauto
    have hnd' : (L₁ ++ T₂.reverse).Nodup :=
      qsb_nodup_append_right_of_mem_eq
        (qsb_nodup_append_of_mem_eq hnd hL₁nd hL₁mem)
        (List.nodup_reverse.mpr hT₂nd) (fun _ => List.mem_reverse)
    have hBrev_ne : B.reverse ≠ [] := by simpa using hBne
    have hAB_ch : ((a :: atail) ++ B.reverse).IsChain G.Adj := by
      refine qsb_isChain_append (hA ▸ hAch) (qsb_isChain_reverse hBch) (fun _ _ => ?_)
      rw [List.head_reverse, hBlast]; exact hxr1_adj
    have hL₁ch : L₁.IsChain G.Adj := by
      refine qsb_isChain_append hAB_ch (List.isChain_singleton w) (fun _ _ => ?_)
      rw [List.getLast_append_of_ne_nil _ hBrev_ne, List.getLast_reverse,
        List.head_singleton]
      exact hwBhead.symm
    have hRch : (L₁ ++ T₂.reverse).IsChain G.Adj := by
      refine qsb_isChain_append hL₁ch (qsb_isChain_reverse hT₂ch) (fun _ _ => ?_)
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil w []), List.getLast_singleton,
        List.head_reverse]
      exact hl2w.symm
    exact ⟨L₁ ++ T₂.reverse, hnd', hRch, fun z => by rw [List.mem_append, hL₁mem, List.mem_reverse]⟩

omit [Fintype α] in
private lemma qsb_partition_mid {G : SimpleGraph α} {S : Finset α} :
    ∀ mid : List (List α),
      mid.flatten.Nodup →
      (∀ p ∈ mid, p ≠ [] ∧ p.IsChain G.Adj ∧ ∀ hp : p ≠ [], p.head hp ∈ S ∧ p.getLast hp ∈ S) →
      ∃ (S1s : List α) (S2s : List (List α)),
        (S1s ++ S2s.flatten).Nodup ∧
        (∀ x, x ∈ S1s ∨ x ∈ S2s.flatten ↔ x ∈ mid.flatten) ∧
        (∀ v ∈ S1s, v ∈ S) ∧
        (∀ p ∈ S2s, p ≠ [] ∧ p.IsChain G.Adj ∧
          ∀ hp : p ≠ [], p.head hp ∈ S ∧ p.getLast hp ∈ S ∧ p.head hp ≠ p.getLast hp)
  | [], _, _ => ⟨[], [], List.nodup_nil, fun _ => by simp, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | p :: ps, hnd, hmid => by
    have hnd_app : (p ++ ps.flatten).Nodup := by simpa [List.flatten_cons] using hnd
    have hp_nd : p.Nodup := (List.nodup_append.mp hnd_app).1
    have hps_nd : ps.flatten.Nodup := (List.nodup_append.mp hnd_app).2.1
    have hdisj_p : ∀ a ∈ p, ∀ b ∈ ps.flatten, a ≠ b := (List.nodup_append.mp hnd_app).2.2
    obtain ⟨hpne, hpch, hpend⟩ := hmid p List.mem_cons_self
    obtain ⟨S1s, S2s, hSnd, hSmem, hS1, hS2⟩ :=
      qsb_partition_mid ps hps_nd (fun q hq => hmid q (List.mem_cons_of_mem p hq))
    cases hp_eq : p with
    | nil => exact (hpne hp_eq).elim
    | cons a t =>
      cases ht_eq : t with
      | nil =>
        have haS : a ∈ S := by
          have := (hpend hpne).1; simpa [hp_eq] using this
        have haNS : a ∉ S1s ++ S2s.flatten := by
          intro h
          have ha_ps : a ∈ ps.flatten := (hSmem a).mp (List.mem_append.mp h)
          exact hdisj_p a (by simp [hp_eq]) a ha_ps rfl
        refine ⟨a :: S1s, S2s, List.nodup_cons.mpr ⟨haNS, hSnd⟩, fun x => ?_, ?_, hS2⟩
        · simp only [List.mem_cons, List.flatten_cons, List.mem_append]
          have := hSmem x; tauto
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact haS
          · exact hS1 v hv'
      | cons b rest =>
        have hp_hl : ∀ hp : p ≠ [], p.head hp ≠ p.getLast hp := by
          intro _
          have hnd_ab : (a :: b :: rest).Nodup := by rw [← ht_eq, ← hp_eq]; exact hp_nd
          have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hnd_ab).1
          have hlast_mem : (b :: rest).getLast (List.cons_ne_nil b rest) ∈ b :: rest :=
            List.getLast_mem _
          intro heq
          have h1 : p.head hpne = a := by simp [hp_eq]
          have h2 : p.getLast hpne = (b :: rest).getLast (List.cons_ne_nil b rest) := by
            simp [hp_eq, ht_eq]
          rw [h1, h2] at heq
          exact ha_not (heq ▸ hlast_mem)
        have hnd' : (S1s ++ (p :: S2s).flatten).Nodup := by
          rw [List.flatten_cons]
          have hS1_nd : S1s.Nodup := (List.nodup_append.mp hSnd).1
          have hS2_nd : S2s.flatten.Nodup := (List.nodup_append.mp hSnd).2.1
          have hdisj_12 : ∀ x ∈ S1s, ∀ y ∈ S2s.flatten, x ≠ y := (List.nodup_append.mp hSnd).2.2
          have hpS2_nd : (p ++ S2s.flatten).Nodup := by
            rw [List.nodup_append]
            exact ⟨hp_nd, hS2_nd, fun x hx y hy => hdisj_p x hx y ((hSmem y).mp (Or.inr hy))⟩
          rw [List.nodup_append]
          refine ⟨hS1_nd, hpS2_nd, fun x hx y hy => ?_⟩
          rcases List.mem_append.mp hy with hyp | hy2
          · exact (hdisj_p y hyp x ((hSmem x).mp (Or.inl hx))).symm
          · exact hdisj_12 x hx y hy2
        refine ⟨S1s, p :: S2s, hnd', fun x => ?_, hS1, ?_⟩
        · rw [hp_eq, ht_eq]
          simp only [List.flatten_cons, List.mem_append]
          have := hSmem x; tauto
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨hpne, hpch, fun hp => ⟨(hpend hp).1, (hpend hp).2, hp_hl hp⟩⟩
          · exact hS2 q hq'

omit [Fintype α] [DecidableEq α] in
private lemma qsb_walk_support_isChain {G : SimpleGraph α} :
    ∀ {a b : α} (p : G.Walk a b), p.support.IsChain G.Adj
  | _, _, Walk.nil => List.isChain_singleton _
  | _, _, Walk.cons hab q => by
    rw [Walk.support_cons]
    cases q with
    | nil => exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton _⟩
    | cons hbc r =>
      exact List.isChain_cons_cons.mpr ⟨hab, qsb_walk_support_isChain (Walk.cons hbc r)⟩

private lemma qsb_case_21 [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α))
    (hmatch : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬G.Adj x y → G.Adj x z)
    (hcommon : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → ∃ w ∈ I, G.Adj x w ∧ G.Adj y w)
    {T₁ T₂ : List α} {v₁ : α} (hT₁ne : T₁ ≠ []) (hT₂ne : T₂ ≠ [])
    (hT1v1T2_nd : (T₁ ++ [v₁] ++ T₂).Nodup)
    (hT₁ch : T₁.IsChain G.Adj) (hT₂ch : T₂.IsChain G.Adj)
    (hT₁l : T₁.getLast hT₁ne ∈ S) (hT₂l : T₂.getLast hT₂ne ∈ S) (hv₁S : v₁ ∈ S)
    (hcov_all : ∀ x : α, x ∈ T₁ ∨ x = v₁ ∨ x ∈ T₂) :
    HasHamiltonianPath G := by
  have hT1v1_nd : (T₁ ++ [v₁]).Nodup := (List.nodup_append.mp hT1v1T2_nd).1
  have hT2_nd : T₂.Nodup := (List.nodup_append.mp hT1v1T2_nd).2.1
  have hT1_nd : T₁.Nodup := (List.nodup_append.mp hT1v1_nd).1
  have hv1NT1 : v₁ ∉ T₁ := fun h => (List.nodup_append.mp hT1v1_nd).2.2 v₁ h v₁ (by simp) rfl
  have hv1NT2 : v₁ ∉ T₂ := fun h => (List.nodup_append.mp hT1v1T2_nd).2.2 v₁ (by simp) v₁ h rfl
  have hT12_nd : (T₁ ++ T₂).Nodup := by
    rw [List.nodup_append]
    exact ⟨hT1_nd, hT2_nd, fun a ha b hb =>
      (List.nodup_append.mp hT1v1T2_nd).2.2 a (List.mem_append_left _ ha) b hb⟩
  let r₁ := T₁.getLast hT₁ne
  let l₂ := T₂.getLast hT₂ne
  have hr1v1 : r₁ ≠ v₁ := fun h => hv1NT1 (h ▸ List.getLast_mem hT₁ne)
  have hl2v1 : l₂ ≠ v₁ := fun h => hv1NT2 (h ▸ List.getLast_mem hT₂ne)
  have hr1l2 : r₁ ≠ l₂ :=
    (List.nodup_append.mp hT12_nd).2.2 r₁ (List.getLast_mem hT₁ne) l₂ (List.getLast_mem hT₂ne)
  by_cases hboth : G.Adj r₁ v₁ ∧ G.Adj v₁ l₂
  · have hnd' : ((T₁ ++ [v₁]) ++ T₂.reverse).Nodup :=
      qsb_nodup_append_right_of_mem_eq hT1v1T2_nd (List.nodup_reverse.mpr hT2_nd)
        (fun _ => List.mem_reverse)
    have h12 : (T₁ ++ [v₁]).IsChain G.Adj :=
      qsb_isChain_append hT₁ch (List.isChain_singleton v₁) (fun _ _ => by simpa using hboth.1)
    have hch' : ((T₁ ++ [v₁]) ++ T₂.reverse).IsChain G.Adj := by
      refine qsb_isChain_append h12 (qsb_isChain_reverse hT₂ch) (fun _ _ => ?_)
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v₁ []), List.getLast_singleton,
        List.head_reverse]
      exact hboth.2
    refine hasHamiltonianPath_of_chain ((T₁ ++ [v₁]) ++ T₂.reverse) hnd' hch' (fun x => ?_)
    simp only [List.mem_append, List.mem_singleton, List.mem_reverse]
    have := hcov_all x; tauto
  · have h12adj : G.Adj r₁ l₂ := by
      by_cases h1 : G.Adj r₁ v₁
      · have hn2 : ¬G.Adj l₂ v₁ := fun h => hboth ⟨h1, h.symm⟩
        exact (hmatch l₂ hT₂l v₁ hv₁S r₁ hT₁l hl2v1 hr1l2.symm hr1v1.symm hn2).symm
      · exact hmatch r₁ hT₁l v₁ hv₁S l₂ hT₂l hr1v1 hr1l2 hl2v1.symm h1
    let Q := T₁ ++ T₂.reverse
    have hQnd : Q.Nodup :=
      qsb_nodup_append_right_of_mem_eq hT12_nd (List.nodup_reverse.mpr hT2_nd)
        (fun _ => List.mem_reverse)
    have hQch : Q.IsChain G.Adj := by
      refine qsb_isChain_append hT₁ch (qsb_isChain_reverse hT₂ch) (fun _ _ => ?_)
      rw [List.head_reverse]; exact h12adj
    have hv1NQ : v₁ ∉ Q := by simp [Q, hv1NT1, hv1NT2]
    have hcov_Q : ∀ x : α, x = v₁ ∨ x ∈ Q := fun x => by
      have := hcov_all x
      simp only [Q, List.mem_append, List.mem_reverse]; tauto
    by_cases h1 : G.Adj r₁ v₁
    · have hn2 : ¬G.Adj v₁ l₂ := fun h => hboth ⟨h1, h⟩
      obtain ⟨w, hwI, hv1w, _⟩ := hcommon v₁ hv₁S l₂ hT₂l hl2v1.symm hn2
      have hwQ : w ∈ Q := (hcov_Q w).resolve_left (fun h =>
        Finset.disjoint_left.mp hdisj hv₁S (h ▸ hwI))
      obtain ⟨Q', hQ'nd, hQ'ch, hQ'mem⟩ :=
        qsb_insert_common_nb hcov hIind hmatch hQnd hQch hv₁S hv1NQ hT₂l
          hl2v1.symm hn2 hwI hwQ hv1w
      exact hasHamiltonianPath_of_chain Q' hQ'nd hQ'ch (fun x => (hQ'mem x).mpr (hcov_Q x))
    · have hn1 : ¬G.Adj v₁ r₁ := fun h => h1 h.symm
      obtain ⟨w, hwI, hv1w, _⟩ := hcommon v₁ hv₁S r₁ hT₁l hr1v1.symm hn1
      have hwQ : w ∈ Q := (hcov_Q w).resolve_left (fun h =>
        Finset.disjoint_left.mp hdisj hv₁S (h ▸ hwI))
      obtain ⟨Q', hQ'nd, hQ'ch, hQ'mem⟩ :=
        qsb_insert_common_nb hcov hIind hmatch hQnd hQch hv₁S hv1NQ hT₁l
          hr1v1.symm hn1 hwI hwQ hv1w
      exact hasHamiltonianPath_of_chain Q' hQ'nd hQ'ch (fun x => (hQ'mem x).mpr (hcov_Q x))

private lemma qsb_case_22 [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α))
    (hmatch : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬G.Adj x y → G.Adj x z)
    (hcommon : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → ∃ w ∈ I, G.Adj x w ∧ G.Adj y w)
    {T₁ T₂ : List α} {v₁ v₂ : α} (hT₁ne : T₁ ≠ []) (hT₂ne : T₂ ≠ [])
    (hnd22 : (T₁ ++ [v₁, v₂] ++ T₂).Nodup)
    (hT₁ch : T₁.IsChain G.Adj) (hT₂ch : T₂.IsChain G.Adj)
    (hT₁l : T₁.getLast hT₁ne ∈ S) (hT₂l : T₂.getLast hT₂ne ∈ S)
    (hv₁S : v₁ ∈ S) (hv₂S : v₂ ∈ S)
    (hcov_all : ∀ x : α, x ∈ T₁ ∨ x = v₁ ∨ x = v₂ ∨ x ∈ T₂) :
    HasHamiltonianPath G := by
  have hT1_12_nd : (T₁ ++ [v₁, v₂]).Nodup := (List.nodup_append.mp hnd22).1
  have h12_nd : ([v₁, v₂] : List α).Nodup := (List.nodup_append.mp hT1_12_nd).2.1
  have hv12 : v₁ ≠ v₂ := fun h => (List.nodup_cons.mp h12_nd).1 (by simp [h])
  by_cases h12 : G.Adj v₁ v₂
  · obtain ⟨R, hRnd, hRch, hRmem⟩ :=
      qsb_attach_two_SI hmatch (List.cons_ne_nil v₁ [v₂]) hT₁ne hT₂ne hnd22
        (List.isChain_cons_cons.mpr ⟨h12, List.isChain_singleton v₂⟩) hT₁ch hT₂ch
        hv₁S (by simpa using hv₂S) (by simpa using hv12) hT₁l hT₂l
    refine hasHamiltonianPath_of_chain R hRnd hRch (fun x => (hRmem x).mpr ?_)
    have := hcov_all x; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · have hT1_nd : T₁.Nodup := (List.nodup_append.mp hT1_12_nd).1
    have hT2_nd : T₂.Nodup := (List.nodup_append.mp hnd22).2.1
    have hv1NT1 : v₁ ∉ T₁ := fun h => (List.nodup_append.mp hT1_12_nd).2.2 v₁ h v₁ (by simp) rfl
    have hv2NT1 : v₂ ∉ T₁ := fun h => (List.nodup_append.mp hT1_12_nd).2.2 v₂ h v₂ (by simp) rfl
    have hv1NT2 : v₁ ∉ T₂ := fun h => (List.nodup_append.mp hnd22).2.2 v₁ (by simp) v₁ h rfl
    have hv2NT2 : v₂ ∉ T₂ := fun h => (List.nodup_append.mp hnd22).2.2 v₂ (by simp) v₂ h rfl
    let r₁ := T₁.getLast hT₁ne
    let l₂ := T₂.getLast hT₂ne
    have hr1v1 : r₁ ≠ v₁ := fun h => hv1NT1 (h ▸ List.getLast_mem hT₁ne)
    have hr1v2 : r₁ ≠ v₂ := fun h => hv2NT1 (h ▸ List.getLast_mem hT₁ne)
    have hl2v1 : l₂ ≠ v₁ := fun h => hv1NT2 (h ▸ List.getLast_mem hT₂ne)
    have hl2v2 : l₂ ≠ v₂ := fun h => hv2NT2 (h ▸ List.getLast_mem hT₂ne)
    have hr1v2_adj : G.Adj r₁ v₂ :=
      (hmatch v₂ hv₂S v₁ hv₁S r₁ hT₁l hv12.symm hr1v2.symm hr1v1.symm (fun h => h12 h.symm)).symm
    have hv2l2_adj : G.Adj v₂ l₂ :=
      hmatch v₂ hv₂S v₁ hv₁S l₂ hT₂l hv12.symm hl2v2.symm hl2v1.symm (fun h => h12 h.symm)
    let Q := (T₁ ++ [v₂]) ++ T₂.reverse
    have hT1v2_nd : (T₁ ++ [v₂]).Nodup := List.nodup_append.mpr
      ⟨hT1_nd, List.nodup_singleton v₂, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact fun h => hv2NT1 (h ▸ ha)⟩
    have hQnd : Q.Nodup := by
      rw [List.nodup_append]
      refine ⟨hT1v2_nd, List.nodup_reverse.mpr hT2_nd, fun a ha b hb => ?_⟩
      have hb' : b ∈ T₂ := List.mem_reverse.mp hb
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact (List.nodup_append.mp hnd22).2.2 a (List.mem_append_left _ ha1) b hb'
      · rw [List.mem_singleton.mp ha2]; exact fun h => hv2NT2 (h ▸ hb')
    have hQch : Q.IsChain G.Adj := by
      have hL : (T₁ ++ [v₂]).IsChain G.Adj :=
        qsb_isChain_append hT₁ch (List.isChain_singleton v₂) (fun _ _ => by simpa using hr1v2_adj)
      refine qsb_isChain_append hL (qsb_isChain_reverse hT₂ch) (fun _ _ => ?_)
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v₂ []),
        List.getLast_singleton, List.head_reverse]
      exact hv2l2_adj
    have hv1NQ : v₁ ∉ Q := by simp [Q, hv1NT1, hv1NT2, hv12]
    have hcov_Q : ∀ x : α, x = v₁ ∨ x ∈ Q := fun x => by
      have := hcov_all x
      simp only [Q, List.mem_append, List.mem_singleton, List.mem_reverse]; tauto
    obtain ⟨w, hwI, hv1w, _⟩ := hcommon v₁ hv₁S v₂ hv₂S hv12 h12
    have hwQ : w ∈ Q := (hcov_Q w).resolve_left (fun h =>
      Finset.disjoint_left.mp hdisj hv₁S (h ▸ hwI))
    obtain ⟨Q', hQ'nd, hQ'ch, hQ'mem⟩ :=
      qsb_insert_common_nb hcov hIind hmatch hQnd hQch hv₁S hv1NQ hv₂S
        hv12 h12 hwI hwQ hv1w
    exact hasHamiltonianPath_of_chain Q' hQ'nd hQ'ch (fun x => (hQ'mem x).mpr (hcov_Q x))

omit [Fintype α] [DecidableEq α] in
private lemma qsb_build_Q_of_ge3 {G : SimpleGraph α} {S : Finset α}
    (hmatch : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬G.Adj x y → G.Adj x z)
    {v₁ v₂ v₃ : α} {tail₁ : List α}
    (hnd : (v₁ :: v₂ :: v₃ :: tail₁).Nodup)
    (hv₁S : v₁ ∈ S) (hv₂S : v₂ ∈ S) (hv₃S : v₃ ∈ S) (htailS : ∀ u ∈ tail₁, u ∈ S) :
    ∃ Q : List α, ∃ hQne : Q ≠ [],
      Q.Nodup ∧ Q.IsChain G.Adj ∧
      Q.head hQne ∈ S ∧ Q.getLast hQne ∈ S ∧ Q.head hQne ≠ Q.getLast hQne ∧
      ∀ x, x ∈ Q ↔ x ∈ v₁ :: v₂ :: v₃ :: tail₁ := by
  have hv1_not : v₁ ∉ v₂ :: v₃ :: tail₁ := (List.nodup_cons.mp hnd).1
  have h23t_nd : (v₂ :: v₃ :: tail₁).Nodup := (List.nodup_cons.mp hnd).2
  have hv2_not : v₂ ∉ v₃ :: tail₁ := (List.nodup_cons.mp h23t_nd).1
  have h3t_nd : (v₃ :: tail₁).Nodup := (List.nodup_cons.mp h23t_nd).2
  have hv3_not : v₃ ∉ tail₁ := (List.nodup_cons.mp h3t_nd).1
  have htail_nd : tail₁.Nodup := (List.nodup_cons.mp h3t_nd).2
  have hv12 : v₁ ≠ v₂ := fun h => hv1_not (by simp [h])
  have hv13 : v₁ ≠ v₃ := fun h => hv1_not (by simp [h])
  have hv23 : v₂ ≠ v₃ := fun h => hv2_not (by simp [h])
  have hQ₀_ex : ∃ Q₀ : List α, ∃ hQ₀ne : Q₀ ≠ [],
      Q₀.Nodup ∧ Q₀.IsChain G.Adj ∧
      Q₀.head hQ₀ne ∈ S ∧ Q₀.getLast hQ₀ne ∈ S ∧ Q₀.head hQ₀ne ≠ Q₀.getLast hQ₀ne ∧
      ∀ x, x ∈ Q₀ ↔ x = v₁ ∨ x = v₂ ∨ x = v₃ := by
    by_cases h12 : G.Adj v₁ v₂
    · by_cases h23 : G.Adj v₂ v₃
      · exact ⟨[v₁, v₂, v₃], List.cons_ne_nil _ _, by simp [hv12, hv13, hv23],
          List.isChain_cons_cons.mpr ⟨h12, List.isChain_cons_cons.mpr ⟨h23, List.isChain_singleton _⟩⟩,
          by simpa using hv₁S, by simpa using hv₃S, by simpa using hv13, fun x => by simp⟩
      · have h31 : G.Adj v₃ v₁ :=
          hmatch v₃ hv₃S v₂ hv₂S v₁ hv₁S hv23.symm hv13.symm hv12.symm (fun h => h23 h.symm)
        exact ⟨[v₃, v₁, v₂], List.cons_ne_nil _ _, by simp [hv12, hv13.symm, hv23.symm],
          List.isChain_cons_cons.mpr ⟨h31, List.isChain_cons_cons.mpr ⟨h12, List.isChain_singleton _⟩⟩,
          by simpa using hv₃S, by simpa using hv₂S, by simpa using hv23.symm, fun x => by simp; tauto⟩
    · have h13 : G.Adj v₁ v₃ := hmatch v₁ hv₁S v₂ hv₂S v₃ hv₃S hv12 hv13 hv23 h12
      have h32 : G.Adj v₃ v₂ :=
        (hmatch v₂ hv₂S v₁ hv₁S v₃ hv₃S hv12.symm hv23 hv13 (fun h => h12 h.symm)).symm
      exact ⟨[v₁, v₃, v₂], List.cons_ne_nil _ _, by simp [hv12, hv13, hv23.symm],
        List.isChain_cons_cons.mpr ⟨h13, List.isChain_cons_cons.mpr ⟨h32, List.isChain_singleton _⟩⟩,
        by simpa using hv₁S, by simpa using hv₂S, by simpa using hv12, fun x => by simp; tauto⟩
  obtain ⟨Q₀, hQ₀ne, hQ₀nd, hQ₀ch, hQ₀h, hQ₀l, hQ₀hl, hQ₀mem⟩ := hQ₀_ex
  have htailQ₀_nd : (tail₁ ++ Q₀).Nodup := by
    rw [List.nodup_append]
    refine ⟨htail_nd, hQ₀nd, fun a ha b hb => ?_⟩
    rcases (hQ₀mem b).mp hb with rfl | rfl | rfl
    · exact fun h => hv1_not (List.mem_cons_of_mem v₂ (List.mem_cons_of_mem v₃ (h ▸ ha)))
    · exact fun h => hv2_not (List.mem_cons_of_mem v₃ (h ▸ ha))
    · exact fun h => hv3_not (h ▸ ha)
  obtain ⟨Q, hQne, hQnd, hQch, hQh, hQl, hQhl, hQmem⟩ :=
    qsb_absorb_S1s hmatch tail₁ Q₀ hQ₀ne htailQ₀_nd hQ₀ch hQ₀h hQ₀l hQ₀hl htailS
  exact ⟨Q, hQne, hQnd, hQch, hQh, hQl, hQhl, fun x => by
    rw [hQmem, hQ₀mem]; simp only [List.mem_cons]; tauto⟩

/-- **Unconditional Path Re-Chaining**:
Any Hamiltonian path of the clique-completion `qsb_cliqueCompletion G S` lifts unconditionally to a
Hamiltonian path of `G` when `G[S]` is a matching-deleted clique and every non-adjacent pair in `S`
shares a common neighbor in `I`! -/
private lemma qsb_hasHamiltonianPath_of_cliqueCompletion [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α))
    (hmatch : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬G.Adj x y → G.Adj x z)
    (hcommon : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → ∃ w ∈ I, G.Adj x w ∧ G.Adj y w)
    (hham : HasHamiltonianPath (qsb_cliqueCompletion G S)) :
    HasHamiltonianPath G := by
  obtain ⟨u, v, p, hp⟩ := hham
  let P := p.support
  have hPcov : ∀ x : α, x ∈ P := fun x => List.count_pos_iff.mp (by rw [hp x]; omega)
  have hPnd : P.Nodup := List.nodup_iff_count_le_one.mpr (fun x => by rw [hp x])
  have hPch : P.IsChain (qsb_cliqueCompletion G S).Adj := qsb_walk_support_isChain p
  set ps := qsb_splitParts S P with hps_def
  obtain ⟨hps_flat, hps_ne, hps_ch, hps_parts⟩ := qsb_splitParts_spec G S P hPch
  rw [← hps_def] at hps_flat hps_ne hps_ch hps_parts
  have hps_nd : ps.flatten.Nodup := hps_flat.symm ▸ hPnd
  have hps_cov : ∀ x : α, x ∈ ps.flatten := fun x => hps_flat.symm ▸ hPcov x
  cases hps_eq : ps with
  | nil =>
    obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
    have := hps_cov v₀; simp [hps_eq] at this
  | cons T₁ rest =>
    cases hrest_eq : rest with
    | nil =>
      have hT₁eq : T₁ = P := by
        have := hps_flat; simp [hps_eq, hrest_eq] at this; exact this
      exact hasHamiltonianPath_of_chain T₁ (hT₁eq ▸ hPnd)
        (hps_ch T₁ (by rw [hps_eq]; exact List.mem_cons_self)) (fun x => hT₁eq ▸ hPcov x)
    | cons _ _ =>
      have hrest_ne : rest ≠ [] := by rw [hrest_eq]; exact List.cons_ne_nil _ _
      let mid := rest.dropLast
      let p_last := rest.getLast hrest_ne
      have hrest_split : rest = mid ++ [p_last] := (List.dropLast_append_getLast hrest_ne).symm
      have hps_split : ps = T₁ :: (mid ++ [p_last]) := by rw [hps_eq, hrest_split]
      have hT₁ne : T₁ ≠ [] := hps_ne T₁ (by rw [hps_split]; exact List.mem_cons_self)
      have hT₁ch : T₁.IsChain G.Adj := hps_ch T₁ (by rw [hps_split]; exact List.mem_cons_self)
      have hplast_mem : p_last ∈ ps := by rw [hps_split]; simp
      have hplast_ne : p_last ≠ [] := hps_ne p_last hplast_mem
      have hplast_ch : p_last.IsChain G.Adj := hps_ch p_last hplast_mem
      -- Extract `S`-endpoint conditions from `hps_parts`.
      have hparts' : (T₁ :: (mid ++ [p_last])).IsChain
          (fun p q => ∀ (hp : p ≠ []) (hq : q ≠ []), p.getLast hp ∈ S ∧ q.head hq ∈ S) :=
        hps_split ▸ hps_parts
      have hT₁l : T₁.getLast hT₁ne ∈ S := by
        have hne_mp : mid ++ [p_last] ≠ [] := List.append_ne_nil_of_right_ne_nil mid (List.cons_ne_nil _ _)
        cases hmp : mid ++ [p_last] with
        | nil => exact (hne_mp hmp).elim
        | cons q qs =>
          have hqne : q ≠ [] := hps_ne q (by rw [hps_split, hmp]; simp)
          exact ((List.isChain_cons_cons.mp (hmp ▸ hparts')).1 hT₁ne hqne).1
      have hplast_h : p_last.head hplast_ne ∈ S := by
        have h1 : ((T₁ :: mid) ++ [p_last]).IsChain
            (fun p q => ∀ (hp : p ≠ []) (hq : q ≠ []), p.getLast hp ∈ S ∧ q.head hq ∈ S) := by
          simpa [List.cons_append] using hparts'
        have hlink := (List.isChain_append.mp h1).2.2
        have hTm_ne : T₁ :: mid ≠ [] := List.cons_ne_nil T₁ mid
        let prev := (T₁ :: mid).getLast hTm_ne
        have hprev_mem : prev ∈ ps := by
          have hpm : prev ∈ T₁ :: mid := List.getLast_mem hTm_ne
          rw [hps_split]
          rcases List.mem_cons.mp hpm with hpeq | hm
          · rw [hpeq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)
        have hprev_ne : prev ≠ [] := hps_ne prev hprev_mem
        exact (hlink prev (by rw [Option.mem_def, List.getLast?_eq_some_getLast hTm_ne])
          p_last (by simp) hprev_ne hplast_ne).2
      have hmid_spec : ∀ p ∈ mid, p ≠ [] ∧ p.IsChain G.Adj ∧
          ∀ hp : p ≠ [], p.head hp ∈ S ∧ p.getLast hp ∈ S := by
        intro p hp
        have hp_ps : p ∈ ps := by rw [hps_split]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hp)
        refine ⟨hps_ne p hp_ps, hps_ch p hp_ps, fun hpne => ?_⟩
        obtain ⟨L₁, L₂, hmid_eq⟩ := List.append_of_mem hp
        have hchain_eq : ((T₁ :: L₁) ++ (p :: (L₂ ++ [p_last]))).IsChain
            (fun q r => ∀ (hq : q ≠ []) (hr : r ≠ []), q.getLast hq ∈ S ∧ r.head hr ∈ S) := by
          simpa [hmid_eq, List.cons_append, List.append_assoc] using hparts'
        have hheadS : p.head hpne ∈ S := by
          have hlink := (List.isChain_append.mp hchain_eq).2.2
          have hL1ne : T₁ :: L₁ ≠ [] := List.cons_ne_nil T₁ L₁
          let prev := (T₁ :: L₁).getLast hL1ne
          have hprev_ps : prev ∈ ps := by
            have hpm : prev ∈ T₁ :: L₁ := List.getLast_mem hL1ne
            rw [hps_split, hmid_eq]
            rcases List.mem_cons.mp hpm with hpeq | h1
            · rw [hpeq]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h1))
          exact (hlink prev (by rw [Option.mem_def, List.getLast?_eq_some_getLast hL1ne])
            p (by simp) (hps_ne prev hprev_ps) hpne).2
        have hlastS : p.getLast hpne ∈ S := by
          have htail : (p :: (L₂ ++ [p_last])).IsChain
              (fun q r => ∀ (hq : q ≠ []) (hr : r ≠ []), q.getLast hq ∈ S ∧ r.head hr ∈ S) :=
            (List.isChain_append.mp hchain_eq).2.1
          have hL2ne : L₂ ++ [p_last] ≠ [] :=
            List.append_ne_nil_of_right_ne_nil L₂ (List.cons_ne_nil _ _)
          cases hL2p : L₂ ++ [p_last] with
          | nil => exact (hL2ne hL2p).elim
          | cons nxt nxts =>
            have hnxt_ps : nxt ∈ ps := by
              rw [hps_split, hmid_eq]
              have hnm : nxt ∈ L₂ ++ [p_last] := by rw [hL2p]; exact List.mem_cons_self
              rcases List.mem_append.mp hnm with h2 | hlast
              · exact List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
              · rw [List.mem_singleton.mp hlast]; simp
            exact ((List.isChain_cons_cons.mp (hL2p ▸ htail)).1 hpne (hps_ne nxt hnxt_ps)).1
        exact ⟨hheadS, hlastS⟩
      -- Orient `T₂ := p_last.reverse` so both `T₁` and `T₂` end in `S`.
      let T₂ := p_last.reverse
      have hT₂ne : T₂ ≠ [] := by simpa [T₂] using hplast_ne
      have hT₂ch : T₂.IsChain G.Adj := qsb_isChain_reverse hplast_ch
      have hT₂l : T₂.getLast hT₂ne ∈ S := by simpa [T₂] using hplast_h
      have hflat_split : (T₁ ++ mid.flatten ++ T₂).Nodup := by
        have h0 : (T₁ ++ mid.flatten ++ p_last).Nodup := by
          simpa [hps_split, List.flatten_cons, List.flatten_append, List.flatten_singleton,
            List.append_assoc] using hps_nd
        exact qsb_nodup_append_right_of_mem_eq h0
          (List.nodup_reverse.mpr (List.nodup_append.mp h0).2.1) (fun _ => List.mem_reverse)
      have hcov_split : ∀ x : α, x ∈ T₁ ∨ x ∈ mid.flatten ∨ x ∈ T₂ := by
        intro x
        have hx := hps_cov x
        rw [hps_split] at hx
        simp only [List.flatten_cons, List.flatten_append, List.mem_append] at hx
        simpa [T₂, List.mem_reverse] using hx
      have hmid_nd : mid.flatten.Nodup := (List.nodup_append.mp (List.nodup_append.mp hflat_split).1).2.1
      obtain ⟨S1s, S2s, hS12_nd, hS12_mem, hS1_spec, hS2_spec⟩ :=
        qsb_partition_mid mid hmid_nd hmid_spec
      have hnd_all : (T₁ ++ (S1s ++ S2s.flatten) ++ T₂).Nodup := by
        have h1 : (T₁ ++ (S1s ++ S2s.flatten)).Nodup :=
          qsb_nodup_append_right_of_mem_eq (List.nodup_append.mp hflat_split).1 hS12_nd
            (fun x => by rw [List.mem_append]; exact hS12_mem x)
        exact qsb_nodup_append_of_mem_eq hflat_split h1 (fun x => by
          simp only [List.mem_append]; have := hS12_mem x; tauto)
      have hcov_all : ∀ x : α, x ∈ T₁ ∨ x ∈ S1s ∨ x ∈ S2s.flatten ∨ x ∈ T₂ := by
        intro x
        rcases hcov_split x with h1 | h2 | h3
        · exact Or.inl h1
        · rcases (hS12_mem x).mpr h2 with h2a | h2b
          · exact Or.inr (Or.inl h2a)
          · exact Or.inr (Or.inr (Or.inl h2b))
        · exact Or.inr (Or.inr (Or.inr h3))
      -- Helper to finish once we have a non-trivial `S`-endpoint path `Q` covering `S1s ∪ S2s.flatten`.
      have hfinish_Q : ∀ (Q : List α) (hQne : Q ≠ []),
          Q.Nodup → Q.IsChain G.Adj →
          Q.head hQne ∈ S → Q.getLast hQne ∈ S → Q.head hQne ≠ Q.getLast hQne →
          (∀ x, x ∈ Q ↔ x ∈ S1s ∨ x ∈ S2s.flatten) → HasHamiltonianPath G := by
        intro Q hQne hQnd hQch hQh hQl hQhl hQmem
        have hT1Q : (T₁ ++ Q).Nodup :=
          qsb_nodup_append_right_of_mem_eq (List.nodup_append.mp hnd_all).1 hQnd
            (fun x => by rw [hQmem, List.mem_append])
        have hT1QT2 : (T₁ ++ Q ++ T₂).Nodup :=
          qsb_nodup_append_of_mem_eq hnd_all hT1Q (fun x => by
            simp only [List.mem_append]; rw [hQmem])
        obtain ⟨R, hRnd, hRch, hRmem⟩ :=
          qsb_attach_two_SI hmatch hQne hT₁ne hT₂ne hT1QT2 hQch hT₁ch hT₂ch hQh hQl hQhl hT₁l hT₂l
        refine hasHamiltonianPath_of_chain R hRnd hRch (fun x => (hRmem x).mpr ?_)
        rcases hcov_all x with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl ((hQmem x).mpr (Or.inl h2)))
        · exact Or.inr (Or.inl ((hQmem x).mpr (Or.inr h3)))
        · exact Or.inr (Or.inr h4)
      -- Now split on `S2s`:
      cases hS2_eq : S2s with
      | cons Q₀ rest₂ =>
        obtain ⟨hQ₀ne, hQ₀ch, hQ₀end⟩ := hS2_spec Q₀ (by rw [hS2_eq]; exact List.mem_cons_self)
        obtain ⟨hQ₀h, hQ₀l, hQ₀hl⟩ := hQ₀end hQ₀ne
        have hS2_nd : (Q₀ ++ rest₂.flatten).Nodup := by
          have := (List.nodup_append.mp hS12_nd).2.1
          simpa [hS2_eq, List.flatten_cons] using this
        obtain ⟨Q₁, hQ₁ne, hQ₁nd, hQ₁ch, hQ₁h, hQ₁l, hQ₁hl, hQ₁mem⟩ :=
          qsb_chain_S2s hmatch rest₂ Q₀ hQ₀ne hS2_nd hQ₀ch hQ₀h hQ₀l hQ₀hl
            (fun q hq => hS2_spec q (by rw [hS2_eq]; exact List.mem_cons_of_mem Q₀ hq))
        have hS1Q1_nd : (S1s ++ Q₁).Nodup :=
          qsb_nodup_append_right_of_mem_eq hS12_nd hQ₁nd (fun x => by
            rw [hQ₁mem]; simp [hS2_eq, List.flatten_cons])
        obtain ⟨Q, hQne, hQnd, hQch, hQh, hQl, hQhl, hQmem⟩ :=
          qsb_absorb_S1s hmatch S1s Q₁ hQ₁ne hS1Q1_nd hQ₁ch hQ₁h hQ₁l hQ₁hl hS1_spec
        exact hfinish_Q Q hQne hQnd hQch hQh hQl hQhl (fun x => by
          rw [hQmem, hQ₁mem]; simp only [hS2_eq, List.flatten_cons, List.mem_append])
      | nil =>
        have hnd_S1 : (T₁ ++ S1s ++ T₂).Nodup := by simpa [hS2_eq] using hnd_all
        have hcov_S1 : ∀ x : α, x ∈ T₁ ∨ x ∈ S1s ∨ x ∈ T₂ := by
          intro x; rcases hcov_all x with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · simp [hS2_eq] at h
          · exact Or.inr (Or.inr h)
        have hS1_nd : S1s.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_S1).1).2.1
        cases hS1_eq : S1s with
        | nil =>
          have h12_nd : (T₁ ++ T₂).Nodup := by simpa [hS1_eq] using hnd_S1
          have h12_cov : ∀ x : α, x ∈ T₁ ∨ x ∈ T₂ := fun x => by
            rcases hcov_S1 x with h | h | h
            · exact Or.inl h
            · simp [hS1_eq] at h
            · exact Or.inr h
          let r₁ := T₁.getLast hT₁ne
          let l₂ := T₂.getLast hT₂ne
          by_cases hadj : G.Adj r₁ l₂
          · have hnd' : (T₁ ++ T₂.reverse).Nodup :=
              qsb_nodup_append_right_of_mem_eq h12_nd
                (List.nodup_reverse.mpr (List.nodup_append.mp h12_nd).2.1) (fun _ => List.mem_reverse)
            have hch' : (T₁ ++ T₂.reverse).IsChain G.Adj := by
              refine qsb_isChain_append hT₁ch (qsb_isChain_reverse hT₂ch) (fun _ _ => ?_)
              rw [List.head_reverse]; exact hadj
            exact hasHamiltonianPath_of_chain (T₁ ++ T₂.reverse) hnd' hch'
              (fun x => by simp [List.mem_append, List.mem_reverse]; exact h12_cov x)
          · have hr1l2 : r₁ ≠ l₂ := (List.nodup_append.mp h12_nd).2.2 r₁ (List.getLast_mem hT₁ne)
              l₂ (List.getLast_mem hT₂ne)
            obtain ⟨w, hwI, hr1w, hl2w⟩ := hcommon r₁ hT₁l l₂ hT₂l hr1l2 hadj
            rcases h12_cov w with hw1 | hw2
            · obtain ⟨R, hRnd, hRch, hRmem⟩ :=
                qsb_case_200_aux hdisj hcov hIind hmatch hT₁ne hT₂ne h12_nd hT₁ch hT₂ch hT₁l hT₂l
                  hadj hwI hw1 hl2w
              exact hasHamiltonianPath_of_chain R hRnd hRch (fun x => (hRmem x).mpr (h12_cov x))
            · have h21_nd : (T₂ ++ T₁).Nodup := by
                rw [List.nodup_append] at h12_nd ⊢
                exact ⟨h12_nd.2.1, h12_nd.1, fun a ha b hb => (h12_nd.2.2 b hb a ha).symm⟩
              obtain ⟨R, hRnd, hRch, hRmem⟩ :=
                qsb_case_200_aux hdisj hcov hIind hmatch hT₂ne hT₁ne h21_nd hT₂ch hT₁ch hT₂l hT₁l
                  (fun h => hadj h.symm) hwI hw2 hr1w
              exact hasHamiltonianPath_of_chain R hRnd hRch
                (fun x => (hRmem x).mpr (h12_cov x).symm)
        | cons v₁ rest₁ =>
          cases hrest₁_eq : rest₁ with
          | nil =>
            exact qsb_case_21 hdisj hcov hIind hmatch hcommon hT₁ne hT₂ne
              (by simpa [hS1_eq, hrest₁_eq] using hnd_S1) hT₁ch hT₂ch hT₁l hT₂l
              (hS1_spec v₁ (by rw [hS1_eq]; exact List.mem_cons_self))
              (fun x => by
                have := hcov_S1 x; simp only [hS1_eq, hrest₁_eq, List.mem_singleton] at this; exact this)
          | cons v₂ rest₂ =>
            cases hrest₂_eq : rest₂ with
            | nil =>
              exact qsb_case_22 hdisj hcov hIind hmatch hcommon hT₁ne hT₂ne
                (by simpa [hS1_eq, hrest₁_eq, hrest₂_eq] using hnd_S1) hT₁ch hT₂ch hT₁l hT₂l
                (hS1_spec v₁ (by rw [hS1_eq]; exact List.mem_cons_self))
                (hS1_spec v₂ (by rw [hS1_eq, hrest₁_eq]; simp))
                (fun x => by
                  have := hcov_S1 x
                  simp only [hS1_eq, hrest₁_eq, hrest₂_eq, List.mem_cons, List.not_mem_nil, or_false] at this
                  tauto)
            | cons v₃ tail₁ =>
              have hS1_nd' : (v₁ :: v₂ :: v₃ :: tail₁).Nodup := by
                rw [← hrest₂_eq, ← hrest₁_eq, ← hS1_eq]; exact hS1_nd
              obtain ⟨Q, hQne, hQnd, hQch, hQh, hQl, hQhl, hQmem⟩ :=
                qsb_build_Q_of_ge3 hmatch hS1_nd'
                  (hS1_spec v₁ (by rw [hS1_eq]; simp))
                  (hS1_spec v₂ (by rw [hS1_eq, hrest₁_eq]; simp))
                  (hS1_spec v₃ (by rw [hS1_eq, hrest₁_eq, hrest₂_eq]; simp))
                  (fun u hu => hS1_spec u (by rw [hS1_eq, hrest₁_eq, hrest₂_eq]; simp [hu]))
              refine hfinish_Q Q hQne hQnd hQch hQh hQl hQhl (fun x => ?_)
              rw [hQmem, hS1_eq, hrest₁_eq, hrest₂_eq, hS2_eq]
              simp

/-- **QUASI-SPLIT MATCHING-DELETED CLIQUE ALL-`κ` RESOLUTION (`quasiSplit_matching_wow199_complete`)**:
For **every** `κ(G) ≥ 1`, every finite connected nontrivial graph `G` satisfying
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` with a partition `V(G) = S ⊔ I` where:
- `I` is an independent set,
- `G[S]` is a matching-deleted clique (`K_{|S|} - M`, i.e., every vertex of `S` misses at most one
  other vertex of `S`), and
- `disjNonAdjPairs G S = 0` (every non-adjacent pair in `S` shares a common neighbor in `I`),
has a **Hamiltonian path**! -/
theorem quasiSplit_matching_wow199_complete [Nontrivial α]
    (G : SimpleGraph α) {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α))
    (hmatch : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬G.Adj x y → G.Adj x z)
    (hdisj0 : disjNonAdjPairs G S = 0)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    HasHamiltonianPath G := by
  have hcommon : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → ∃ w ∈ I, G.Adj x w ∧ G.Adj y w :=
    fun _ hx _ hy hxy hnadj =>
      qsb_common_nb_of_disjNonAdjPairs_zero hcov hIind hdisj0 hx hy hxy hnadj
  have hle : G ≤ qsb_cliqueCompletion G S := qsb_le_cliqueCompletion G S
  have hconn_cl : (qsb_cliqueCompletion G S).Connected := hconn.mono hle
  have hκ_mono : vertexConnectivity G ≤ vertexConnectivity (qsb_cliqueCompletion G S) :=
    vertexConnectivity_mono hle
  have htree_le : largestInducedTreeSize (qsb_cliqueCompletion G S) ≤ largestInducedTreeSize G :=
    qsb_cliqueCompletion_tree_le hdisj hcov hIind hcommon
  have hκ_cl : largestInducedTreeSize (qsb_cliqueCompletion G S) - 2 ≤
      vertexConnectivity (qsb_cliqueCompletion G S) := by omega
  have hham_cl : HasHamiltonianPath (qsb_cliqueCompletion G S) :=
    split_wow199_complete (qsb_cliqueCompletion G S)
      (qsb_cliqueCompletion_isSplit hdisj hcov hIind) hconn_cl hκ_cl
  exact qsb_hasHamiltonianPath_of_cliqueCompletion hdisj hcov hIind hmatch hcommon hham_cl

/-- **High-Degree Quasi-Split Matching-Deleted Clique Corollary
(`quasiSplit_matching_high_deg_wow199_complete`)**:
If every vertex `x ∈ S` is adjacent to strictly more than half of `I`
(`I.card < 2 * (I.filter (G.Adj x)).card`), then `disjNonAdjPairs G S = 0` holds automatically,
yielding `HasHamiltonianPath G` for all `κ(G) ≥ 1`! -/
theorem quasiSplit_matching_high_deg_wow199_complete [Nontrivial α]
    (G : SimpleGraph α) {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α))
    (hmatch : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬G.Adj x y → G.Adj x z)
    (hdeg : open scoped Classical in ∀ x ∈ S, I.card < 2 * (I.filter (G.Adj x)).card)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    HasHamiltonianPath G := by
  classical
  have hdisj0 : disjNonAdjPairs G S = 0 := by
    unfold disjNonAdjPairs
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨_, _, hD⟩
    obtain ⟨hxS, hyS⟩ := Finset.mem_product.mp hp
    let Nx := I.filter (G.Adj p.1)
    let Ny := I.filter (G.Adj p.2)
    have hNx : I.card < 2 * Nx.card := hdeg p.1 hxS
    have hNy : I.card < 2 * Ny.card := hdeg p.2 hyS
    have hunion_le : (Nx ∪ Ny).card ≤ I.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hcard_ui := Finset.card_union_add_card_inter Nx Ny
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Nx ∩ Ny).card)
    have hwNx : w ∈ Nx := (Finset.mem_inter.mp hw).1
    have hwNy : w ∈ Ny := (Finset.mem_inter.mp hw).2
    have hwI : w ∈ I := (Finset.mem_filter.mp hwNx).1
    have hwNS : w ∉ S := fun h => Finset.disjoint_left.mp hdisj h hwI
    let c := (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨w, hwNS⟩
    have hcx : c ∈ compNbhd G S p.1 :=
      mem_compNbhd.mpr ⟨⟨w, hwNS⟩, rfl, (Finset.mem_filter.mp hwNx).2⟩
    have hcy : c ∈ compNbhd G S p.2 :=
      mem_compNbhd.mpr ⟨⟨w, hwNS⟩, rfl, (Finset.mem_filter.mp hwNy).2⟩
    exact Finset.disjoint_left.mp hD hcx hcy
  exact quasiSplit_matching_wow199_complete G hdisj hcov hIind hmatch hdisj0 hconn hκ

end QuasiSplitMatching

/-! ### Part 2: Generalized Bauer–Broersma–Veldman Impossibility Theorem (All `κ ≥ 3`) -/

section GeneralizedBBV

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **GENERALIZED BAUER–BROERSMA–VELDMAN IMPOSSIBILITY THEOREM (`not_wow199_of_generalized_BBV`)**:
For **every** `κ(G) ≥ 3`, NO finite simple graph `G` satisfying
`G.Connected ∧ 3 ≤ vertexConnectivity G ∧ largestInducedTreeSize G - 2 ≤ vertexConnectivity G`
can admit a generalized Bauer–Broersma–Veldman decomposition:
- a core vertex set `T` of size `ℓ := T.card`,
- `m ≥ 2 * T.card + 3` pairwise-disjoint nonempty interiors `M : Fin m → Finset α` disjoint from `T`,
- external attachment sets `A : Fin m → Finset α` each of size `≤ 2` and disjoint from every `M j`,
  such that every neighbor of a vertex in `M i` lies in `M i ∪ T ∪ A i`, and
- every interior `M i` is **either** non-clique (`¬G.IsClique (M i : Set α)`) **or** possesses a
  cut-vertex `u ∈ M i` with `(M i).erase u` nonempty and separated from `A i`. -/
theorem not_wow199_of_generalized_BBV
    (G : SimpleGraph α) {m : ℕ} (T : Finset α)
    (M A : Fin m → Finset α)
    (hm : 2 * T.card + 3 ≤ m)
    (hMne : ∀ i : Fin m, (M i).Nonempty)
    (hMdisj : ∀ i j : Fin m, i ≠ j → Disjoint (M i) (M j))
    (hMT : ∀ i : Fin m, Disjoint (M i) T)
    (hAcard : ∀ i : Fin m, (A i).card ≤ 2)
    (hAM : ∀ i j : Fin m, Disjoint (A i) (M j))
    (hAttach : ∀ i : Fin m, ∀ v ∈ M i, ∀ w : α, G.Adj v w → w ∈ M i ∨ w ∈ T ∨ w ∈ A i)
    (hStruct : ∀ i : Fin m,
      ¬G.IsClique (M i : Set α) ∨
      ∃ u ∈ M i, ((M i).erase u).Nonempty ∧
        ∀ v ∈ (M i).erase u, ∀ w ∈ A i, ¬G.Adj v w) :
    ¬(G.Connected ∧ 3 ≤ vertexConnectivity G ∧
      largestInducedTreeSize G - 2 ≤ vertexConnectivity G) := by
  classical
  rintro ⟨_, hk3, hκ⟩
  set k := vertexConnectivity G
  -- Define each interior's active core: delete the cut-vertex `u_i` when present (Type B), else keep `M i` (Type A).
  let isTypeB : Fin m → Prop := fun i =>
    ∃ u ∈ M i, ((M i).erase u).Nonempty ∧ ∀ v ∈ (M i).erase u, ∀ w ∈ A i, ¬G.Adj v w
  let core : Fin m → Finset α := fun i =>
    if h : isTypeB i then (M i).erase h.choose else M i
  have hcore_sub : ∀ i, core i ⊆ M i := by
    intro i; dsimp only [core]; split_ifs with h
    · exact Finset.erase_subset _ _
    · exact Finset.Subset.refl _
  have hcore_ne : ∀ i, (core i).Nonempty := by
    intro i; dsimp only [core]; split_ifs with h
    · exact h.choose_spec.2.1
    · exact hMne i
  have hcore_disj : ∀ i j : Fin m, i ≠ j → Disjoint (core i) (core j) :=
    fun i j hij => (hMdisj i j hij).mono (hcore_sub i) (hcore_sub j)
  have hcore_no_cross : ∀ i j : Fin m, i ≠ j →
      ∀ v ∈ core i, ∀ w ∈ core j, ¬G.Adj v w := by
    intro i j hij v hv w hw hvw
    have hvM : v ∈ M i := hcore_sub i hv
    have hwM : w ∈ M j := hcore_sub j hw
    rcases hAttach i v hvM w hvw with hwMi | hwT | hwAi
    · exact Finset.disjoint_left.mp (hMdisj i j hij) hwMi hwM
    · exact Finset.disjoint_left.mp (hMT j) hwM hwT
    · exact Finset.disjoint_left.mp (hAM i j) hwAi hwM
  -- Establish `[Nontrivial α]` using `m ≥ 3` and disjoint nonempty cores `0` and `1`.
  have : Nontrivial α := by
    obtain ⟨v₀, hv₀⟩ := hcore_ne ⟨0, by omega⟩
    obtain ⟨v₁, hv₁⟩ := hcore_ne ⟨1, by omega⟩
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h => by
      have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hne : v₀ ≠ v₁ := fun h =>
      Finset.disjoint_left.mp (hcore_disj ⟨0, by omega⟩ ⟨1, by omega⟩ h01) hv₀ (h ▸ hv₁)
    exact ⟨⟨v₀, v₁, hne⟩⟩
  -- Build separator `S := univ \ ⋃_i core i` so `T ⊆ S` and `G - S` has vertex set `⋃_i core i`.
  set U : Finset α := Finset.univ.biUnion core
  set S : Finset α := Finset.univ \ U
  have hTS : T ⊆ S := by
    intro t ht
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun htU => ?_⟩
    obtain ⟨i, _, hti⟩ := Finset.mem_biUnion.mp htU
    exact Finset.disjoint_left.mp (hMT i) (hcore_sub i hti) ht
  have hmemU_iff : ∀ v : α, v ∉ S ↔ v ∈ U := fun v => by
    simp [S]
  let H := G.induce ((S : Set α)ᶜ)
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  -- Every vertex `v` in a component `c` of `H` lies in the SAME `core i`.
  have hwalk_same_core : ∀ {a b : {v : α // v ∉ S}} (_p : H.Walk a b) (i : Fin m),
      a.1 ∈ core i → b.1 ∈ core i := by
    intro a b p
    induction p with
    | nil => intro _ h; exact h
    | @cons x y z hxy _ ih =>
      intro i hxi
      have hyU : y.1 ∈ U := (hmemU_iff y.1).mp y.2
      obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hyU
      have hij : i = j := by
        by_contra hne
        exact hcore_no_cross i j hne x.1 hxi y.1 hyj hxy
      exact ih i (hij ▸ hyj)
  have howner_ex : ∀ c : H.ConnectedComponent,
      ∃ i : Fin m, ∀ v : {v : α // v ∉ S}, H.connectedComponentMk v = c → v.1 ∈ core i := by
    intro c
    obtain ⟨v₀, hv₀c⟩ := Quot.exists_rep c
    obtain ⟨i, _, hv₀i⟩ := Finset.mem_biUnion.mp ((hmemU_iff v₀.1).mp v₀.2)
    refine ⟨i, fun v hv => ?_⟩
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hv₀c.trans hv.symm)
    exact hwalk_same_core p i hv₀i
  let owner : H.ConnectedComponent → Fin m := fun c => (howner_ex c).choose
  have howner_spec : ∀ (c : H.ConnectedComponent) (v : {v : α // v ∉ S}),
      H.connectedComponentMk v = c → v.1 ∈ core (owner c) :=
    fun c => (howner_ex c).choose_spec
  have howner_eq : ∀ (i : Fin m) (v : {v : α // v ∉ S}),
      v.1 ∈ core i → owner (H.connectedComponentMk v) = i := by
    intro i v hvi
    have hvo : v.1 ∈ core (owner (H.connectedComponentMk v)) := howner_spec _ v rfl
    by_contra hne
    exact Finset.disjoint_left.mp (hcore_disj _ i hne) hvo hvi
  -- Define component buckets `Ci i`, T-neighborhoods `NT c`, and non-clique weights `wt c`.
  let Ci : Fin m → Finset H.ConnectedComponent :=
    fun i => Finset.univ.filter (fun c => owner c = i)
  let NT : H.ConnectedComponent → Finset α :=
    fun c => T.filter (fun t => c ∈ compNbhd G S t)
  let isNC : H.ConnectedComponent → Prop := fun c =>
    ¬G.IsClique {v : α | ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c}
  let wt : H.ConnectedComponent → ℕ := fun c => if isNC c then 2 else 1
  -- Connectivity separation helper: any `c ∈ Ci i` with cut set `K` blocking exits has `k ≤ K.card`.
  have hsep_bound : ∀ (i : Fin m) (c : H.ConnectedComponent), c ∈ Ci i →
      ∀ (K : Finset α),
        (∀ v : α, ∀ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c → v ∉ K) →
        (∃ j : Fin m, j ≠ i ∧ ∃ w ∈ core j, w ∉ K) →
        (∀ v : α, ∀ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c →
          ∀ w : α, G.Adj v w → w ∉ K → w ∈ core i) →
        k ≤ K.card := by
    intro i c _ K hdisjK ⟨j, hij, w₀, hw₀j, hw₀NK⟩ hclosed
    refine vertexConnectivity_le_of_not_connected_compl (G := G) (S := K) ?_
    intro hconnK
    obtain ⟨v₀, hv₀c⟩ := Quot.exists_rep c
    have hv₀NK : v₀.1 ∉ K := hdisjK v₀.1 v₀.2 hv₀c
    obtain ⟨p⟩ := hconnK.preconnected ⟨v₀.1, hv₀NK⟩ ⟨w₀, hw₀NK⟩
    have hstay : ∀ {x y : {v : α // v ∉ K}} (_q : (G.induce ((K : Set α)ᶜ)).Walk x y),
        (∃ hx : x.1 ∉ S, H.connectedComponentMk ⟨x.1, hx⟩ = c) →
        ∃ hy : y.1 ∉ S, H.connectedComponentMk ⟨y.1, hy⟩ = c := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons a b d hab _ ih =>
        rintro ⟨haS, hac⟩
        have hbcore : b.1 ∈ core i := hclosed a.1 haS hac b.1 hab b.2
        have hbS : b.1 ∉ S := (hmemU_iff b.1).mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hbcore⟩)
        have hbc : H.connectedComponentMk ⟨b.1, hbS⟩ = c :=
          (SimpleGraph.ConnectedComponent.sound (Adj.reachable (show H.Adj ⟨a.1, haS⟩ ⟨b.1, hbS⟩ from hab))).symm.trans hac
        exact ih ⟨hbS, hbc⟩
    obtain ⟨hw₀S, hw₀c⟩ := hstay p ⟨v₀.2, hv₀c⟩
    have hw₀i : w₀ ∈ core i := by
      have ho : owner c = i := (Finset.mem_filter.mp ‹c ∈ Ci i›).2
      rw [← ho]; exact howner_spec c ⟨w₀, hw₀S⟩ hw₀c
    exact Finset.disjoint_left.mp (hcore_disj i j hij.symm) hw₀i hw₀j
  -- Every interior `i : Fin m` contributes at least `k - 1` to `∑ c ∈ Ci i, wt c * (NT c).card`!
  have hbucket_lb : ∀ i : Fin m, k - 1 ≤ ∑ c ∈ Ci i, wt c * (NT c).card := by
    intro i
    -- Pick a different interior `j ≠ i` (exists since `m ≥ 3`).
    obtain ⟨j, hij⟩ : ∃ j : Fin m, j ≠ i := by
      by_cases h0 : (⟨0, by omega⟩ : Fin m) = i
      · exact ⟨⟨1, by omega⟩, fun h => by
          have : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h.symm)
          omega⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    obtain ⟨w₀, hw₀j⟩ := hcore_ne j
    have hCi_ne : (Ci i).Nonempty := by
      obtain ⟨v₀, hv₀⟩ := hcore_ne i
      have hv₀S : v₀ ∉ S := (hmemU_iff v₀).mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv₀⟩)
      exact ⟨H.connectedComponentMk ⟨v₀, hv₀S⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, howner_eq i ⟨v₀, hv₀S⟩ hv₀⟩⟩
    by_cases hB : isTypeB i
    · -- Type B: every `c ∈ Ci i` is separated by `insert u_i (NT c)` (`|NT c| ≥ k - 1`).
      obtain ⟨c₀, hc₀⟩ := hCi_ne
      let u := hB.choose
      have huM : u ∈ M i := hB.choose_spec.1
      have husep : ∀ v ∈ (M i).erase u, ∀ w ∈ A i, ¬G.Adj v w := hB.choose_spec.2.2
      have hcore_eq : core i = (M i).erase u := by
        simp only [core, hB, ↓reduceDIte]; rfl
      have hk_le : k ≤ (insert u (NT c₀)).card := by
        refine hsep_bound i c₀ hc₀ (insert u (NT c₀)) ?_ ⟨j, hij, w₀, hw₀j, ?_⟩ ?_
        · intro v hv hvc hvK
          have hvcore : v ∈ core i := by
            have ho : owner c₀ = i := (Finset.mem_filter.mp hc₀).2
            rw [← ho]; exact howner_spec c₀ ⟨v, hv⟩ hvc
          rw [hcore_eq] at hvcore
          rcases Finset.mem_insert.mp hvK with rfl | hvNT
          · exact (Finset.mem_erase.mp hvcore).1 rfl
          · exact Finset.disjoint_left.mp (hMT i) (Finset.mem_of_mem_erase hvcore)
              (Finset.mem_filter.mp hvNT).1
        · intro hwK
          rcases Finset.mem_insert.mp hwK with rfl | hwNT
          · exact Finset.disjoint_left.mp (hMdisj i j hij.symm) huM (hcore_sub j hw₀j)
          · exact Finset.disjoint_left.mp (hMT j) (hcore_sub j hw₀j) (Finset.mem_filter.mp hwNT).1
        · intro v hv hvc w hvw hwNK
          have hvcore : v ∈ core i := by
            have ho : owner c₀ = i := (Finset.mem_filter.mp hc₀).2
            rw [← ho]; exact howner_spec c₀ ⟨v, hv⟩ hvc
          rw [hcore_eq] at hvcore ⊢
          rcases hAttach i v (Finset.mem_of_mem_erase hvcore) w hvw with hwMi | hwT | hwAi
          · exact Finset.mem_erase.mpr ⟨fun hwu => hwNK (Finset.mem_insert.mpr (Or.inl hwu)), hwMi⟩
          · exfalso
            have hc0_nb : c₀ ∈ compNbhd G S w := mem_compNbhd.mpr ⟨⟨v, hv⟩, hvc, hvw.symm⟩
            exact hwNK (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwT, hc0_nb⟩))
          · exact (husep v hvcore w hwAi hvw).elim
      have hcard_ins : (insert u (NT c₀)).card ≤ (NT c₀).card + 1 := Finset.card_insert_le u (NT c₀)
      have hNT1 : k - 1 ≤ (NT c₀).card := by omega
      have hwt1 : 1 ≤ wt c₀ := by dsimp only [wt]; split_ifs <;> omega
      have hterm : k - 1 ≤ wt c₀ * (NT c₀).card := by nlinarith
      exact le_trans hterm (Finset.single_le_sum (f := fun c => wt c * (NT c).card) (fun _ _ => Nat.zero_le _) hc₀)
    · -- Type A: `core i = M i` and `¬G.IsClique (M i : Set α)`; every `c ∈ Ci i` has `|NT c| ≥ k - 2`.
      have hnotCl : ¬G.IsClique (M i : Set α) := (hStruct i).resolve_right hB
      have hcore_eq : core i = M i := by simp only [core, hB, ↓reduceDIte]
      have hNT_ge : ∀ c ∈ Ci i, k - 2 ≤ (NT c).card := by
        intro c hc
        have hk_le : k ≤ (A i ∪ NT c).card := by
          refine hsep_bound i c hc (A i ∪ NT c) ?_ ⟨j, hij, w₀, hw₀j, ?_⟩ ?_
          · intro v hv hvc hvK
            have hvM : v ∈ M i := by
              have ho : owner c = i := (Finset.mem_filter.mp hc).2
              rw [← hcore_eq, ← ho]; exact howner_spec c ⟨v, hv⟩ hvc
            rcases Finset.mem_union.mp hvK with hvA | hvNT
            · exact Finset.disjoint_left.mp (hAM i i) hvA hvM
            · exact Finset.disjoint_left.mp (hMT i) hvM (Finset.mem_filter.mp hvNT).1
          · intro hwK
            rcases Finset.mem_union.mp hwK with hwA | hwNT
            · exact Finset.disjoint_left.mp (hAM i j) hwA (hcore_sub j hw₀j)
            · exact Finset.disjoint_left.mp (hMT j) (hcore_sub j hw₀j) (Finset.mem_filter.mp hwNT).1
          · intro v hv hvc w hvw hwNK
            have hvM : v ∈ M i := by
              have ho : owner c = i := (Finset.mem_filter.mp hc).2
              rw [← hcore_eq, ← ho]; exact howner_spec c ⟨v, hv⟩ hvc
            rcases hAttach i v hvM w hvw with hwMi | hwT | hwAi
            · exact hcore_eq.symm ▸ hwMi
            · exfalso
              have hc_nb : c ∈ compNbhd G S w := mem_compNbhd.mpr ⟨⟨v, hv⟩, hvc, hvw.symm⟩
              exact hwNK (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwT, hc_nb⟩))
            · exact (hwNK (Finset.mem_union_left _ hwAi)).elim
        have hule : (A i ∪ NT c).card ≤ (A i).card + (NT c).card := Finset.card_union_le _ _
        have hAi2 : (A i).card ≤ 2 := hAcard i
        omega
      by_cases hcard1 : (Ci i).card = 1
      · obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hcard1
        have hc₀_mem : c₀ ∈ Ci i := by rw [hc₀_eq]; exact Finset.mem_singleton_self c₀
        have hset_eq : {v : α | ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c₀} = (M i : Set α) := by
          ext v
          constructor
          · rintro ⟨hv, hvc⟩
            have ho : owner c₀ = i := (Finset.mem_filter.mp hc₀_mem).2
            have hvcore : v ∈ core i := by rw [← ho]; exact howner_spec c₀ ⟨v, hv⟩ hvc
            exact hcore_eq ▸ hvcore
          · intro hvM
            have hvcore : v ∈ core i := hcore_eq.symm ▸ hvM
            have hvS : v ∉ S := (hmemU_iff v).mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvcore⟩)
            refine ⟨hvS, ?_⟩
            have hmem : H.connectedComponentMk ⟨v, hvS⟩ ∈ Ci i :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, howner_eq i ⟨v, hvS⟩ hvcore⟩
            rw [hc₀_eq, Finset.mem_singleton] at hmem
            exact hmem
        have hnc₀ : isNC c₀ := by dsimp only [isNC]; rw [hset_eq]; exact hnotCl
        have hwt2 : wt c₀ = 2 := by simp only [wt, hnc₀, ↓reduceIte]
        have hNT₀ := hNT_ge c₀ hc₀_mem
        rw [hc₀_eq, Finset.sum_singleton, hwt2]
        omega
      · have hgt1 : 1 < (Ci i).card := by
          have hpos : 0 < (Ci i).card := Finset.card_pos.mpr hCi_ne
          omega
        obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp hgt1
        have hsub : ({c₁, c₂} : Finset H.ConnectedComponent) ⊆ Ci i := by
          intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl <;> assumption
        have hsum_le := Finset.sum_le_sum_of_subset (f := fun c => wt c * (NT c).card) hsub
        rw [Finset.sum_pair hc12] at hsum_le
        have hwt1 : 1 ≤ wt c₁ := by dsimp only [wt]; split_ifs <;> omega
        have hwt2 : 1 ≤ wt c₂ := by dsimp only [wt]; split_ifs <;> omega
        have h1 := hNT_ge c₁ hc₁
        have h2 := hNT_ge c₂ hc₂
        have hp1 : k - 2 ≤ wt c₁ * (NT c₁).card := by nlinarith
        have hp2 : k - 2 ≤ wt c₂ * (NT c₂).card := by nlinarith
        omega
  -- Double-count `∑ c, wt c * (NT c).card` against `nonClique_component_nbhd_bound`!
  have hCi_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) Ci := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr (fun c hci hcj => hij ?_)
    exact (Finset.mem_filter.mp hci).2.symm.trans (Finset.mem_filter.mp hcj).2
  have hCi_union : Finset.univ.biUnion Ci = (Finset.univ : Finset H.ConnectedComponent) := by
    ext c; simp [Ci]
  have hlower : m * (k - 1) ≤ ∑ c : H.ConnectedComponent, wt c * (NT c).card := by
    calc m * (k - 1)
        = ∑ _i : Fin m, (k - 1) := by simp
      _ ≤ ∑ i : Fin m, ∑ c ∈ Ci i, wt c * (NT c).card :=
          Finset.sum_le_sum (fun i _ => hbucket_lb i)
      _ = ∑ c ∈ Finset.univ.biUnion Ci, wt c * (NT c).card :=
          (Finset.sum_biUnion hCi_disj).symm
      _ = ∑ c : H.ConnectedComponent, wt c * (NT c).card := by rw [hCi_union]
  have hswap : ∑ c : H.ConnectedComponent, wt c * (NT c).card =
      ∑ t ∈ T, ∑ c ∈ compNbhd G S t, wt c := by
    calc ∑ c : H.ConnectedComponent, wt c * (NT c).card
        = ∑ c : H.ConnectedComponent, ∑ t ∈ T, if c ∈ compNbhd G S t then wt c else 0 := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          simp only [NT, Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          split_ifs <;> simp
      _ = ∑ t ∈ T, ∑ c : H.ConnectedComponent, if c ∈ compNbhd G S t then wt c else 0 :=
          Finset.sum_comm
      _ = ∑ t ∈ T, ∑ c ∈ compNbhd G S t, wt c := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext c; simp) (fun _ _ => rfl)
  have hupper : ∑ t ∈ T, ∑ c ∈ compNbhd G S t, wt c ≤ T.card * (k + 1) := by
    calc ∑ t ∈ T, ∑ c ∈ compNbhd G S t, wt c
        ≤ ∑ _t ∈ T, (k + 1) := by
          refine Finset.sum_le_sum (fun t ht => ?_)
          have hwt_eq : ∑ c ∈ compNbhd G S t, wt c =
              (compNbhd G S t).card + ((compNbhd G S t).filter isNC).card := by
            have h1 : ∀ c, wt c = 1 + if isNC c then 1 else 0 := by
              intro c; dsimp only [wt]; split_ifs <;> rfl
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_filter]
            congr 1
          rw [hwt_eq]
          convert nonClique_component_nbhd_bound G hκ S t (hTS ht) using 2
      _ = T.card * (k + 1) := by simp
  have hcontra : m * (k - 1) ≤ T.card * (k + 1) := hlower.trans (hswap ▸ hupper)
  have hcontra_int : (m : ℤ) * ((k : ℤ) - 1) ≤ (T.card : ℤ) * ((k : ℤ) + 1) := by
    have hk1 : (k - 1 : ℕ) = (k : ℤ) - 1 := by omega
    have h1 := Int.ofNat_le.mpr hcontra
    push_cast at h1
    rw [hk1] at h1
    exact h1
  have hm_int : 2 * (T.card : ℤ) + 3 ≤ (m : ℤ) := by omega
  have hk_int : (3 : ℤ) ≤ (k : ℤ) := by omega
  nlinarith

end GeneralizedBBV

end WOW199
