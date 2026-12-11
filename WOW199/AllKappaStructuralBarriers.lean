/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import WOW199.Defs
public import WOW199.UniversalToughness
public import WOW199.SplitTraceable
public import WOW199.IntervalAndCograph
public import WOW199.ClawFreeAllKappa

/-!
# All-`κ` Structural Barriers: Max-Neighborhood Impossibility, `m = 1` Corona/Cograph/2-Matching Theory, and Exact `sc(G) ≤ 1` `gap ≥ +2` Walls

This module formalizes three unified all-`κ` structural results for Written on the Wall II
Conjecture 199 (`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`):

## Part 1: All-`κ` Disjoint Max-Neighborhood Impossibility & Exact Sharpness
- **`allKappa_no_disjoint_maxNbhd`**: For **every** `k ≥ 1`, connected `G` with
  `largestInducedTreeSize G ≤ k + 2`, and independent set `I` with
  `m := max_{x ∉ I} |N_I(x)| ≥ k`, NO two vertices `z₁, z₂ ∉ I` of `I`-degree `m` can have
  disjoint `I`-neighborhoods (3-line corollary of `UniversalToughness.componentNeighborhood_bounds`).
- **`allKappa_no_disjoint_maxNbhd_sharp`**: Exact sharpness at `m = k - 1` for **every** `k ≥ 2`
  via the explicit `(2k + 1)`-vertex distance-2 construction `disjointMaxNbhdSharpGraph k`.

## Part 2: All-`κ` `m = 1` Corona Structure, Cograph Quotient, Toughness, & Simultaneous 2-Matchings
For a maximum independent set `I` with `IsM1MIS G I` (`∀ x ∉ I, |N_I(x)| = 1`), fibers
`m1Fiber G I a`, and fiber quotient graph `m1QuotientGraph G I`:
- **`allKappa_m1_fiber_isClique`** & **`allKappa_m1_fiber_card_ge`**: Every closed fiber
  `insert a (m1Fiber G I a)` is a clique of size `≥ κ(G) + 1`.
- **`allKappa_m1_corona_fiber_bound`**: Every induced tree `T₀ ⊆ G - I` meets at most
  `(k + 2) / 2` distinct fibers (unconditionally, without even requiring clique fibers).
- **`allKappa_m1_quotient_isPkFree`** & **`allKappa_m1_quotient_isP4Free_k4_k5`**:
  `m1QuotientGraph G I` is `P_{(k + 2) / 2 + 1}`-free — in particular, for `k ∈ {4, 5}` (and all
  `k ≤ 5`), `m1QuotientGraph G I` is **`P₄`-free (a cograph)**!
- **`allKappa_m1_toughness_general`** & **`allKappa_m1_two_tough`**:
  For all `k ≥ 2`:
  - Across **every arbitrary** vertex cut `S ⊆ V(G)` (`2 ≤ c(G - S)`),
    `κ(G) * c(G - S) ≤ (κ(G) / 2 + 1) * S.card` (exact-sharp: attained at `S = V_a` when `V_a = K_k`
    joins `k / 2` other fibers, isolating `{a}` plus `k / 2` components).
  - Across **every fiber-closed separator** `S ⊆ V(G)` (`∀ a ∈ I, (S ∩ V_a).Nonempty → {a} ∪ V_a ⊆ S`),
    `κ(G) * c(G - S) ≤ (κ(G) / 2) * S.card` and hence **`2 * c(G - S) ≤ S.card`** (exact 2-toughness!).
- **`allKappa_m1_simultaneous_two_matching`**: For **every** `k ≥ 2` and **every** quotient
  separator `S_Q ⊆ I` of `m1QuotientGraph G I`, König's theorem (proved cleanly via defect-Hall)
  plus 2-Hall produces **simultaneous globally vertex-disjoint 2-matchings**
  `(u (C, i), w (C, i))` (`i : Fin 2`) between `S_V = ⋃_{a ∈ S_Q} V_a` and every lifted component
  `m1QuotCompUnion G I S_Q C`.

## Part 3: Exact `sc(G) ≤ 1` `gap ≥ +2` (`tree ≥ κ + 4`) Barrier Theorems
- **`connected_pi_ge_two_alpha_ge_pi_add_one`**: Every finite connected graph with path-cover
  number `π(G) ≥ r ≥ 2` contains an independent set of size `r + 1`.
- **`sc1_separatorJoin_tree_ge_kappa_add_four`**: Every connected graph with a separator `S`
  (`κ(G) ≤ |S|`), `c(G - S) ≤ |S| + 1`, `∑_C π(C) ≥ |S| + 2`, and a vertex `x ∈ S` universal to
  `G - S` satisfies `vertexConnectivity G + 4 ≤ largestInducedTreeSize G` (`gap ≥ +2`).
- **`generalizedJung_split_tree_ge_kappa_add_four`**: Every split graph `G = (A ⊔ B, I)` with
  `κ(G) ≥ 2`, `|B| ≥ 3`, `W ⊆ I` (`|W| ≥ |A|`, `N_K(W) ⊆ A`), and matching witnesses
  `u_b ∈ I \ W` (`N_B(u_b) = {b}`) satisfies `vertexConnectivity G + 4 ≤ largestInducedTreeSize G`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Part 1: All-`κ` Disjoint Max-Neighborhood Impossibility & Sharpness -/

section DisjointMaxNbhd

/-- **All-`κ` Disjoint Max-Neighborhood Impossibility (`allKappa_no_disjoint_maxNbhd`)**:
For **every** `k ≥ 1`, any connected finite graph `G` with `largestInducedTreeSize G ≤ k + 2`,
independent set `I`, and `m ≥ k` bounding `|N_I(z)| ≤ m` for all `z ∉ I`, NO two vertices
`z₁, z₂ ∉ I` attaining `|N_I(z₁)| = m = |N_I(z₂)|` can have disjoint `I`-neighborhoods. -/
theorem allKappa_no_disjoint_maxNbhd
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected)
    {k m : ℕ} (hk1 : 1 ≤ k) (htree : largestInducedTreeSize G ≤ k + 2)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hmax : open scoped Classical in ∀ z : α, z ∉ I → (I.filter (G.Adj z)).card ≤ m)
    (hkm : k ≤ m)
    {z₁ z₂ : α} (hz₁ : z₁ ∉ I) (hz₂ : z₂ ∉ I)
    (hc₁ : open scoped Classical in (I.filter (G.Adj z₁)).card = m)
    (hc₂ : open scoped Classical in (I.filter (G.Adj z₂)).card = m) :
    open scoped Classical in ¬ Disjoint (I.filter (G.Adj z₁)) (I.filter (G.Adj z₂)) := by
  classical
  intro hdisj
  let S : Finset α := Finset.univ \ I
  let H := G.induce ((S : Set α)ᶜ)
  have hwalk_eq : ∀ {u v : ↥((S : Set α)ᶜ)}, H.Walk u v → u = v := by
    intro u v w
    cases w with
    | nil => rfl
    | @cons _ z _ hadj _ =>
      have huI : u.1 ∈ I := by
        by_contra h; exact u.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      have hzI : z.1 ∈ I := by
        by_contra h; exact z.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      exact (hIind huI hzI (G.ne_of_adj hadj) hadj).elim
  have hmk_inj : Function.Injective H.connectedComponentMk := by
    intro u v h
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact h
    exact hwalk_eq w
  have hcomp_card : ∀ x : α, (compNbhd G S x).card = (I.filter (G.Adj x)).card := by
    intro x
    have hcard_le1 : (I.filter (G.Adj x)).card ≤ (compNbhd G S x).card := by
      by_cases hne : (I.filter (G.Adj x)).Nonempty
      · obtain ⟨v₀, hv₀⟩ := hne
        have hv₀NS : v₀ ∉ S := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mp hv₀).1
        refine Finset.card_le_card_of_injOn
          (fun v => if hv : v ∉ S then H.connectedComponentMk ⟨v, hv⟩
            else H.connectedComponentMk ⟨v₀, hv₀NS⟩) ?_ ?_
        · intro v hv
          obtain ⟨hvI, hxv⟩ := Finset.mem_filter.mp hv
          have hvNS : v ∉ S := fun h => (Finset.mem_sdiff.mp h).2 hvI
          simp only [hvNS]
          exact mem_compNbhd.mpr ⟨⟨v, hvNS⟩, rfl, hxv⟩
        · intro u hu v hv heq
          have huNS : u ∉ S := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mp hu).1
          have hvNS : v ∉ S := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mp hv).1
          simp only [huNS, hvNS] at heq
          exact congrArg Subtype.val (hmk_inj heq)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hcard_le2 : (compNbhd G S x).card ≤ (I.filter (G.Adj x)).card := by
      refine Finset.card_le_card_of_injOn
        (fun C => (Quot.exists_rep C).choose.1) ?_ ?_
      · intro C hC
        obtain ⟨v, hvC, hxv⟩ := mem_compNbhd.mp hC
        have hrep : (Quot.exists_rep C).choose = v :=
          hmk_inj ((Quot.exists_rep C).choose_spec.trans hvC.symm)
        have hval : (Quot.exists_rep C).choose.1 = v.1 := congrArg Subtype.val hrep
        change (Quot.exists_rep C).choose.1 ∈ I.filter (G.Adj x)
        rw [hval]
        have hvI : v.1 ∈ I := by
          by_contra h; exact v.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        exact Finset.mem_filter.mpr ⟨hvI, hxv⟩
      · intro C₁ _ C₂ _ heq
        have hrep_eq : (Quot.exists_rep C₁).choose = (Quot.exists_rep C₂).choose :=
          Subtype.ext heq
        rw [← (Quot.exists_rep C₁).choose_spec, ← (Quot.exists_rep C₂).choose_spec, hrep_eq]
    omega
  have hMmax : ∀ z ∈ S, (compNbhd G S z).card ≤ m := fun z hz => by
    rw [hcomp_card z]
    exact hmax z (Finset.mem_sdiff.mp hz).2
  have hne : z₁ ≠ z₂ := by
    rintro rfl
    have hempty : I.filter (G.Adj z₁) = ∅ := disjoint_self.mp hdisj
    rw [hempty, Finset.card_empty] at hc₁
    omega
  have hdisjC : Disjoint (compNbhd G S z₁) (compNbhd G S z₂) := by
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    obtain ⟨v₁, hv₁C, hz₁v₁⟩ := mem_compNbhd.mp hC1
    obtain ⟨v₂, hv₂C, hz₂v₂⟩ := mem_compNbhd.mp hC2
    have hv_eq : v₁ = v₂ := hmk_inj (hv₁C.trans hv₂C.symm)
    have hv₁I : v₁.1 ∈ I := by
      by_contra h; exact v₁.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_filter.mpr ⟨hv₁I, hz₁v₁⟩)
      (Finset.mem_filter.mpr ⟨hv₁I, hv_eq ▸ hz₂v₂⟩)
  have hbound := (componentNeighborhood_bounds G hconn hk1 htree S hMmax).2.2
    z₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₁⟩)
    z₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₂⟩) hne hdisjC
  rw [hcomp_card z₁, hcomp_card z₂, hc₁, hc₂] at hbound
  omega

/-- Explicit distance-2 sharpness graph on `Fin (2 * k + 1)` (`k ≥ 2`) with `m = k - 1`:
- `0 = z₁`, `1 = w`, `2 = z₂`,
- `3 .. k + 1`: `A` (`k - 1` vertices adjacent to `z₁`),
- `k + 2 .. 2 * k`: `B` (`k - 1` vertices adjacent to `z₂`),
- `w` adjacent to `z₁, z₂`, the first `(k - 1) / 2` vertices of `A`, and the first
  `(k - 1) - (k - 1) / 2` vertices of `B`. -/
def disjointMaxNbhdSharpGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 1)) where
  Adj u v := u ≠ v ∧ (
    (u.1 = 0 ∧ (v.1 = 1 ∨ (3 ≤ v.1 ∧ v.1 < k + 2))) ∨
    (v.1 = 0 ∧ (u.1 = 1 ∨ (3 ≤ u.1 ∧ u.1 < k + 2))) ∨
    (u.1 = 2 ∧ (v.1 = 1 ∨ k + 2 ≤ v.1)) ∨
    (v.1 = 2 ∧ (u.1 = 1 ∨ k + 2 ≤ u.1)) ∨
    (u.1 = 1 ∧ ((3 ≤ v.1 ∧ v.1 < 3 + (k - 1) / 2) ∨
      (k + 2 ≤ v.1 ∧ v.1 < k + 2 + ((k - 1) - (k - 1) / 2)))) ∨
    (v.1 = 1 ∧ ((3 ≤ u.1 ∧ u.1 < 3 + (k - 1) / 2) ∨
      (k + 2 ≤ u.1 ∧ u.1 < k + 2 + ((k - 1) - (k - 1) / 2)))))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma sharp_not_isTree_of_triangle {β : Type*} [DecidableEq β]
    {H : SimpleGraph β} {T : Finset β} (hT : (H.induce (T : Set β)).IsTree)
    {a b c : β} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) : False := by
  let va : ↥(T : Set β) := ⟨a, ha⟩
  let vb : ↥(T : Set β) := ⟨b, hb⟩
  let vc : ↥(T : Set β) := ⟨c, hc⟩
  let cyc : (H.induce (T : Set β)).Walk va va :=
    Walk.cons (show (H.induce (T : Set β)).Adj va vb from hab)
      (Walk.cons (show (H.induce (T : Set β)).Adj vb vc from hbc)
        (Walk.cons (show (H.induce (T : Set β)).Adj vc va from hca) Walk.nil))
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

/-- **Exact Sharpness of `allKappa_no_disjoint_maxNbhd` at `m = k - 1` (ALL `k ≥ 2`)**:
For every `k ≥ 2`, `disjointMaxNbhdSharpGraph k` is connected, satisfies
`largestInducedTreeSize ≤ k + 2`, has independent set `I = {v | 3 ≤ v.1}` with every `z ∉ I`
having `|N_I(z)| = k - 1`, yet `z₁ = 0` and `z₂ = 2` have disjoint `I`-neighborhoods. -/
theorem allKappa_no_disjoint_maxNbhd_sharp (k : ℕ) (hk : 2 ≤ k) :
    open scoped Classical in
    let G := disjointMaxNbhdSharpGraph k
    let I : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun v => 3 ≤ v.1)
    let z₁ : Fin (2 * k + 1) := ⟨0, by omega⟩
    let z₂ : Fin (2 * k + 1) := ⟨2, by omega⟩
    G.Connected ∧
    largestInducedTreeSize G ≤ k + 2 ∧
    G.IsIndepSet (I : Set (Fin (2 * k + 1))) ∧
    (∀ z : Fin (2 * k + 1), z ∉ I → (I.filter (G.Adj z)).card = k - 1) ∧
    z₁ ∉ I ∧ z₂ ∉ I ∧
    Disjoint (I.filter (G.Adj z₁)) (I.filter (G.Adj z₂)) := by
  classical
  let G := disjointMaxNbhdSharpGraph k
  let I : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun v => 3 ≤ v.1)
  let z₁ : Fin (2 * k + 1) := ⟨0, by omega⟩
  let w : Fin (2 * k + 1) := ⟨1, by omega⟩
  let z₂ : Fin (2 * k + 1) := ⟨2, by omega⟩
  have hz1w : G.Adj z₁ w := ⟨by simp [z₁, w, Fin.ext_iff], Or.inl ⟨rfl, Or.inl rfl⟩⟩
  have hz2w : G.Adj z₂ w := ⟨by simp [z₂, w, Fin.ext_iff], Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
  have hconn : G.Connected := by
    have : Nonempty (Fin (2 * k + 1)) := ⟨z₁⟩
    refine ⟨fun a b => ?_⟩
    have hreach : ∀ v : Fin (2 * k + 1), G.Reachable w v := fun v => by
      by_cases hv0 : v.1 = 0
      · exact (show v = z₁ from Fin.ext hv0) ▸ hz1w.symm.reachable
      · by_cases hv1 : v.1 = 1
        · rw [show v = w from Fin.ext hv1]
        · by_cases hv2 : v.1 = 2
          · exact (show v = z₂ from Fin.ext hv2) ▸ hz2w.symm.reachable
          · by_cases hvA : v.1 < k + 2
            · have h1 : G.Adj z₁ v := ⟨fun h => hv0 (congrArg Fin.val h).symm,
                Or.inl ⟨rfl, Or.inr ⟨by omega, hvA⟩⟩⟩
              exact hz1w.symm.reachable.trans h1.reachable
            · have h2 : G.Adj z₂ v := ⟨fun h => hv2 (congrArg Fin.val h).symm,
                Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩))⟩
              exact hz2w.symm.reachable.trans h2.reachable
    exact (hreach a).symm.trans (hreach b)
  have hIind : G.IsIndepSet (I : Set (Fin (2 * k + 1))) := by
    intro a ha b hb _ hadj
    simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    simp only [G, disjointMaxNbhdSharpGraph] at hadj
    rcases hadj.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  -- Helper for counting intervals in `Fin (2 * k + 1)`.
  have hinterval_card : ∀ (a b : ℕ), a ≤ b → b ≤ 2 * k + 1 →
      (Finset.univ.filter (fun v : Fin (2 * k + 1) => a ≤ v.1 ∧ v.1 < b)).card = b - a := by
    intro a b hab hb
    have heq : Finset.univ.filter (fun v : Fin (2 * k + 1) => a ≤ v.1 ∧ v.1 < b) =
        (Finset.range (b - a)).attach.image
          (fun j => ⟨a + j.1, by have := Finset.mem_range.mp j.2; omega⟩) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨v.1 - a, by omega, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, hj, rfl⟩; dsimp; omega
    rw [heq, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_attach, Finset.card_range]
  have hdeg_z1 : I.filter (G.Adj z₁) = Finset.univ.filter (fun v : Fin (2 * k + 1) => 3 ≤ v.1 ∧ v.1 < k + 2) := by
    ext v
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, G, disjointMaxNbhdSharpGraph]
    have hz1v : z₁.1 = 0 := rfl
    constructor
    · rintro ⟨hv3, _, h⟩
      rcases h with ⟨_, h1 | h1⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun heq => by have := congrArg Fin.val heq; omega,
        Or.inl ⟨hz1v, Or.inr ⟨h1, h2⟩⟩⟩
  have hdeg_z2 : I.filter (G.Adj z₂) = Finset.univ.filter (fun v : Fin (2 * k + 1) => k + 2 ≤ v.1 ∧ v.1 < 2 * k + 1) := by
    ext v
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, G, disjointMaxNbhdSharpGraph]
    have hz2v : z₂.1 = 2 := rfl
    constructor
    · rintro ⟨hv3, _, h⟩
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1 | h1⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, fun heq => by have := congrArg Fin.val heq; omega,
        Or.inr (Or.inr (Or.inl ⟨hz2v, Or.inr h1⟩))⟩
  have hdeg_w : I.filter (G.Adj w) =
      Finset.univ.filter (fun v : Fin (2 * k + 1) => 3 ≤ v.1 ∧ v.1 < 3 + (k - 1) / 2) ∪
      Finset.univ.filter (fun v : Fin (2 * k + 1) => k + 2 ≤ v.1 ∧ v.1 < k + 2 + ((k - 1) - (k - 1) / 2)) := by
    ext v
    simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, G,
      disjointMaxNbhdSharpGraph]
    have hwv : w.1 = 1 := rfl
    constructor
    · rintro ⟨hv3, _, h⟩
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1 | h2⟩ | ⟨h, _⟩
      · omega
      · omega
      · omega
      · omega
      · exact Or.inl h1
      · exact Or.inr h2
      · omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, fun heq => by have := congrArg Fin.val heq; omega,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hwv, Or.inl ⟨h1, h2⟩⟩))))⟩
      · exact ⟨by omega, fun heq => by have := congrArg Fin.val heq; omega,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hwv, Or.inr ⟨h1, h2⟩⟩))))⟩
  have hdeg_all : ∀ z : Fin (2 * k + 1), z ∉ I → (I.filter (G.Adj z)).card = k - 1 := by
    intro z hz
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    by_cases h0 : z.1 = 0
    · have : z = z₁ := Fin.ext h0; rw [this, hdeg_z1, hinterval_card 3 (k + 2) (by omega) (by omega)]; omega
    · by_cases h1 : z.1 = 1
      · have : z = w := Fin.ext h1
        rw [this, hdeg_w, Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2; omega),
          hinterval_card 3 (3 + (k - 1) / 2) (by omega) (by omega),
          hinterval_card (k + 2) (k + 2 + ((k - 1) - (k - 1) / 2)) (by omega) (by omega)]
        omega
      · have : z = z₂ := Fin.ext (by dsimp [z₂]; omega)
        rw [this, hdeg_z2, hinterval_card (k + 2) (2 * k + 1) (by omega) (by omega)]; omega
  have hdisj_z12 : Disjoint (I.filter (G.Adj z₁)) (I.filter (G.Adj z₂)) := by
    rw [hdeg_z1, hdeg_z2, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2; omega
  -- Bound `largestInducedTreeSize G ≤ k + 2` by splitting on `T ∩ {z₁, w, z₂}`.
  have htree : largestInducedTreeSize G ≤ k + 2 := by
    have hne : ({n : ℕ | ∃ T : Finset (Fin (2 * k + 1)), T.card = n ∧
        (G.induce (T : Set (Fin (2 * k + 1)))).IsTree}).Nonempty :=
      ⟨1, {z₁}, Finset.card_singleton z₁, isTree_induce_singleton G z₁⟩
    unfold largestInducedTreeSize
    refine csSup_le hne ?_
    rintro n ⟨T, rfl, hT⟩
    change T.card ≤ k + 2
    set TS := T.filter (fun v => v.1 < 3)
    set TI := T ∩ I
    have hcard_split : T.card = TS.card + TI.card := by
      have hdisjSI : Disjoint TS TI := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
        omega
      rw [← Finset.card_union_of_disjoint hdisjSI]
      congr 1; ext v
      simp only [TS, TI, I, Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
      constructor
      · intro hv; by_cases hlt : v.1 < 3
        · exact Or.inl ⟨hv, hlt⟩
        · exact Or.inr ⟨hv, by omega⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    -- Every `v ∈ TI` when `TS` is nonempty must be adjacent to some vertex of `TS` (since `I` is independent).
    have htouch_TS : ∀ v ∈ TI, ∀ u ∈ TS, ∃ s ∈ TS, G.Adj s v := by
      intro v hv u hu
      have hvT : v ∈ T := (Finset.mem_inter.mp hv).1
      have hvI : v ∈ I := (Finset.mem_inter.mp hv).2
      have huT : u ∈ T := (Finset.mem_filter.mp hu).1
      obtain ⟨p⟩ := hT.1.preconnected ⟨v, hvT⟩ ⟨u, huT⟩
      cases p with
      | nil =>
        have h1 := (Finset.mem_filter.mp hvI).2
        have h2 := (Finset.mem_filter.mp hu).2
        omega
      | @cons _ y _ hvy _ =>
        have hyNS : y.1 ∉ I := fun hyI => hIind hvI hyI (G.ne_of_adj hvy) hvy
        have hy3 : y.1.1 < 3 := by simp [I] at hyNS; exact hyNS
        exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy3⟩, hvy.symm⟩
    have hTS_le3 : TS.card ≤ 3 := by
      calc TS.card ≤ ({z₁, w, z₂} : Finset (Fin (2 * k + 1))).card := Finset.card_le_card (fun v hv => by
            have := (Finset.mem_filter.mp hv).2
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z₁, w, z₂]; omega)
        _ ≤ 3 := Finset.card_le_three
    by_cases h0 : z₁ ∈ T <;> by_cases h1 : w ∈ T <;> by_cases h2 : z₂ ∈ T
    · -- All 3 of `{z₁, w, z₂}` in `T`: no `v ∈ TI` can be adj to both `z₁, w` or both `w, z₂`!
      have hTI_sub : TI ⊆
          Finset.univ.filter (fun v : Fin (2 * k + 1) => 3 + (k - 1) / 2 ≤ v.1 ∧ v.1 < k + 2) ∪
          Finset.univ.filter (fun v : Fin (2 * k + 1) => k + 2 + ((k - 1) - (k - 1) / 2) ≤ v.1 ∧ v.1 < 2 * k + 1) := by
        intro v hv
        have hvT : v ∈ T := (Finset.mem_inter.mp hv).1
        have hv3 : 3 ≤ v.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
        by_cases hvA : v.1 < k + 2
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, hvA⟩
          by_contra hlt
          have hvw : G.Adj w v := ⟨fun heq => by have := congrArg Fin.val heq; dsimp [w] at this; omega,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨hv3, by omega⟩⟩))))⟩
          have hvz1 : G.Adj v z₁ := ⟨fun heq => by have := congrArg Fin.val heq; dsimp [z₁] at this; omega,
            Or.inr (Or.inl ⟨rfl, Or.inr ⟨hv3, hvA⟩⟩)⟩
          exact sharp_not_isTree_of_triangle hT h0 h1 hvT hz1w hvw hvz1
        · apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, v.2⟩
          by_contra hlt
          have hvw : G.Adj w v := ⟨fun heq => by have := congrArg Fin.val heq; dsimp [w] at this; omega,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩))))⟩
          have hvz2 : G.Adj v z₂ := ⟨fun heq => by have := congrArg Fin.val heq; dsimp [z₂] at this; omega,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩)))⟩
          exact sharp_not_isTree_of_triangle hT h2 h1 hvT hz2w hvw hvz2
      have hTI_le : TI.card ≤ k - 1 := by
        calc TI.card
            ≤ (Finset.univ.filter (fun v : Fin (2 * k + 1) => 3 + (k - 1) / 2 ≤ v.1 ∧ v.1 < k + 2)).card +
              (Finset.univ.filter (fun v : Fin (2 * k + 1) => k + 2 + ((k - 1) - (k - 1) / 2) ≤ v.1 ∧ v.1 < 2 * k + 1)).card :=
              (Finset.card_le_card hTI_sub).trans (Finset.card_union_le _ _)
          _ = (k + 2 - (3 + (k - 1) / 2)) + ((2 * k + 1) - (k + 2 + ((k - 1) - (k - 1) / 2))) := by
              rw [hinterval_card _ _ (by omega) (by omega), hinterval_card _ _ (by omega) (by omega)]
          _ = k - 1 := by omega
      omega
    · -- `TS = {z₁, w}`: `TI ⊆ (A \ N(w)) ∪ (B ∩ N(w))`, card `≤ 2 * q ≤ k`.
      have hTS_le2 : TS.card ≤ 2 := by
        calc TS.card ≤ ({z₁, w} : Finset (Fin (2 * k + 1))).card := Finset.card_le_card (fun v hv => by
              have hvT := (Finset.mem_filter.mp hv).1
              have hv3 := (Finset.mem_filter.mp hv).2
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, z₁, w]
              by_contra hnot; exact h2 ((show z₂ = v from Fin.ext (by dsimp [z₂]; omega)) ▸ hvT))
          _ ≤ 2 := Finset.card_le_two
      have hTI_sub : TI ⊆
          Finset.univ.filter (fun v : Fin (2 * k + 1) => 3 + (k - 1) / 2 ≤ v.1 ∧ v.1 < k + 2) ∪
          Finset.univ.filter (fun v : Fin (2 * k + 1) => k + 2 ≤ v.1 ∧ v.1 < k + 2 + ((k - 1) - (k - 1) / 2)) := by
        intro v hv
        have hvT : v ∈ T := (Finset.mem_inter.mp hv).1
        have hv3 : 3 ≤ v.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
        by_cases hvA : v.1 < k + 2
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, hvA⟩
          by_contra hlt
          have hvw : G.Adj w v := ⟨fun heq => by have := congrArg Fin.val heq; dsimp [w] at this; omega,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨hv3, by omega⟩⟩))))⟩
          have hvz1 : G.Adj v z₁ := ⟨fun heq => by have := congrArg Fin.val heq; dsimp [z₁] at this; omega,
            Or.inr (Or.inl ⟨rfl, Or.inr ⟨hv3, hvA⟩⟩)⟩
          exact sharp_not_isTree_of_triangle hT h0 h1 hvT hz1w hvw hvz1
        · apply Finset.mem_union_right
          obtain ⟨s, hsTS, hsv⟩ := htouch_TS v hv z₁ (Finset.mem_filter.mpr ⟨h0, by dsimp [z₁]; omega⟩)
          have hsT := (Finset.mem_filter.mp hsTS).1
          have hs3 := (Finset.mem_filter.mp hsTS).2
          have hsw : s.1 = 1 := by
            by_contra hne1
            by_cases hs2 : s.1 = 2
            · exact h2 ((show z₂ = s from Fin.ext (by dsimp [z₂]; omega)) ▸ hsT)
            · have hs0 : s.1 = 0 := by omega
              simp only [G, disjointMaxNbhdSharpGraph] at hsv
              rcases hsv.2 with ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          simp only [G, disjointMaxNbhdSharpGraph] at hsv
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega, ?_⟩
          rcases hsv.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨h, _⟩ <;> omega
      have hTI_le : TI.card ≤ k := by
        calc TI.card
            ≤ (Finset.univ.filter (fun v : Fin (2 * k + 1) => 3 + (k - 1) / 2 ≤ v.1 ∧ v.1 < k + 2)).card +
              (Finset.univ.filter (fun v : Fin (2 * k + 1) => k + 2 ≤ v.1 ∧ v.1 < k + 2 + ((k - 1) - (k - 1) / 2))).card :=
              (Finset.card_le_card hTI_sub).trans (Finset.card_union_le _ _)
          _ = (k + 2 - (3 + (k - 1) / 2)) + ((k + 2 + ((k - 1) - (k - 1) / 2)) - (k + 2)) := by
              rw [hinterval_card _ _ (by omega) (by omega), hinterval_card _ _ (by omega) (by omega)]
          _ ≤ k := by omega
      omega
    · -- `TS = {z₁, z₂}` without `w`: disconnected, impossible!
      exfalso
      obtain ⟨p⟩ := hT.1.preconnected ⟨z₁, h0⟩ ⟨z₂, h2⟩
      have hstay : ∀ {a b : ↥(T : Set (Fin (2 * k + 1)))},
          (G.induce (T : Set (Fin (2 * k + 1)))).Walk a b →
          (a.1.1 = 0 ∨ (3 ≤ a.1.1 ∧ a.1.1 < k + 2)) →
          (b.1.1 = 0 ∨ (3 ≤ b.1.1 ∧ b.1.1 < k + 2)) := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a c b hac _ ih =>
          intro ha
          apply ih
          have hc_ne1 : c.1.1 ≠ 1 := fun h => h1 ((show w = c.1 from Fin.ext (by dsimp [w]; omega)) ▸ c.2)
          have hGac : G.Adj a.1 c.1 := hac
          simp only [G, disjointMaxNbhdSharpGraph] at hGac
          rcases hGac.2 with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have := hstay p (Or.inl rfl)
      simp only [z₂] at this; omega
    · -- `TS = {z₁}`: `TI ⊆ N_I(z₁)`.
      have hTS_eq1 : TS.card ≤ 1 := by
        calc TS.card ≤ ({z₁} : Finset (Fin (2 * k + 1))).card := Finset.card_le_card (fun v hv => by
              have hvT := (Finset.mem_filter.mp hv).1
              have hv3 := (Finset.mem_filter.mp hv).2
              by_cases hv1 : v.1 = 1
              · exact (h1 ((show w = v from Fin.ext (by dsimp [w]; omega)) ▸ hvT)).elim
              · by_cases hv2 : v.1 = 2
                · exact (h2 ((show z₂ = v from Fin.ext (by dsimp [z₂]; omega)) ▸ hvT)).elim
                · exact Finset.mem_singleton.mpr (Fin.ext (by dsimp [z₁]; omega)))
          _ = 1 := Finset.card_singleton z₁
      have hTI_sub : TI ⊆ I.filter (G.Adj z₁) := by
        intro v hv
        obtain ⟨s, hsTS, hsv⟩ := htouch_TS v hv z₁ (Finset.mem_filter.mpr ⟨h0, by dsimp [z₁]; omega⟩)
        have hsT := (Finset.mem_filter.mp hsTS).1
        have hs3 := (Finset.mem_filter.mp hsTS).2
        have hsz1 : s = z₁ := by
          by_cases hs1 : s.1 = 1
          · exact (h1 ((show w = s from Fin.ext (by dsimp [w]; omega)) ▸ hsT)).elim
          · by_cases hs2 : s.1 = 2
            · exact (h2 ((show z₂ = s from Fin.ext (by dsimp [z₂]; omega)) ▸ hsT)).elim
            · exact Fin.ext (by dsimp [z₁]; omega)
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hv).2, hsz1 ▸ hsv⟩
      have hTI_le : TI.card ≤ k - 1 := by
        calc TI.card ≤ (I.filter (G.Adj z₁)).card := Finset.card_le_card hTI_sub
          _ = k - 1 := hdeg_all z₁ (by simp [I, z₁])
      omega
    · -- `TS = {w, z₂}`: `TI ⊆ (A ∩ N(w)) ∪ (B \ N(w))`, card `≤ 2 * p ≤ k`.
      have hTS_le2 : TS.card ≤ 2 := by
        calc TS.card ≤ ({w, z₂} : Finset (Fin (2 * k + 1))).card := Finset.card_le_card (fun v hv => by
              have hvT := (Finset.mem_filter.mp hv).1
              have hv3 := (Finset.mem_filter.mp hv).2
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, w, z₂]
              by_contra hnot; exact h0 ((show z₁ = v from Fin.ext (by dsimp [z₁]; omega)) ▸ hvT))
          _ ≤ 2 := Finset.card_le_two
      have hTI_sub : TI ⊆
          Finset.univ.filter (fun v : Fin (2 * k + 1) => 3 ≤ v.1 ∧ v.1 < 3 + (k - 1) / 2) ∪
          Finset.univ.filter (fun v : Fin (2 * k + 1) => k + 2 + ((k - 1) - (k - 1) / 2) ≤ v.1 ∧ v.1 < 2 * k + 1) := by
        intro v hv
        have hvT : v ∈ T := (Finset.mem_inter.mp hv).1
        have hv3 : 3 ≤ v.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
        by_cases hvA : v.1 < k + 2
        · apply Finset.mem_union_left
          obtain ⟨s, hsTS, hsv⟩ := htouch_TS v hv w (Finset.mem_filter.mpr ⟨h1, by dsimp [w]; omega⟩)
          have hsT := (Finset.mem_filter.mp hsTS).1
          have hs3 := (Finset.mem_filter.mp hsTS).2
          have hsw : s.1 = 1 := by
            by_contra hne1
            by_cases hs0 : s.1 = 0
            · exact h0 ((show z₁ = s from Fin.ext (by dsimp [z₁]; omega)) ▸ hsT)
            · have hs2 : s.1 = 2 := by omega
              simp only [G, disjointMaxNbhdSharpGraph] at hsv
              rcases hsv.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          simp only [G, disjointMaxNbhdSharpGraph] at hsv
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3, ?_⟩
          rcases hsv.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨h, _⟩ <;> omega
        · apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, v.2⟩
          by_contra hlt
          have hvw : G.Adj w v := ⟨fun heq => by have := congrArg Fin.val heq; dsimp [w] at this; omega,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩))))⟩
          have hvz2 : G.Adj v z₂ := ⟨fun heq => by have := congrArg Fin.val heq; dsimp [z₂] at this; omega,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩)))⟩
          exact sharp_not_isTree_of_triangle hT h2 h1 hvT hz2w hvw hvz2
      have hTI_le : TI.card ≤ k := by
        calc TI.card
            ≤ (Finset.univ.filter (fun v : Fin (2 * k + 1) => 3 ≤ v.1 ∧ v.1 < 3 + (k - 1) / 2)).card +
              (Finset.univ.filter (fun v : Fin (2 * k + 1) => k + 2 + ((k - 1) - (k - 1) / 2) ≤ v.1 ∧ v.1 < 2 * k + 1)).card :=
              (Finset.card_le_card hTI_sub).trans (Finset.card_union_le _ _)
          _ = ((3 + (k - 1) / 2) - 3) + ((2 * k + 1) - (k + 2 + ((k - 1) - (k - 1) / 2))) := by
              rw [hinterval_card _ _ (by omega) (by omega), hinterval_card _ _ (by omega) (by omega)]
          _ ≤ k := by omega
      omega
    · -- `TS = {w}`: `TI ⊆ N_I(w)`.
      have hTS_eq1 : TS.card ≤ 1 := by
        calc TS.card ≤ ({w} : Finset (Fin (2 * k + 1))).card := Finset.card_le_card (fun v hv => by
              have hvT := (Finset.mem_filter.mp hv).1
              have hv3 := (Finset.mem_filter.mp hv).2
              by_cases hv0 : v.1 = 0
              · exact (h0 ((show z₁ = v from Fin.ext (by dsimp [z₁]; omega)) ▸ hvT)).elim
              · by_cases hv2 : v.1 = 2
                · exact (h2 ((show z₂ = v from Fin.ext (by dsimp [z₂]; omega)) ▸ hvT)).elim
                · exact Finset.mem_singleton.mpr (Fin.ext (by dsimp [w]; omega)))
          _ = 1 := Finset.card_singleton w
      have hTI_sub : TI ⊆ I.filter (G.Adj w) := by
        intro v hv
        obtain ⟨s, hsTS, hsv⟩ := htouch_TS v hv w (Finset.mem_filter.mpr ⟨h1, by dsimp [w]; omega⟩)
        have hsT := (Finset.mem_filter.mp hsTS).1
        have hs3 := (Finset.mem_filter.mp hsTS).2
        have hsw : s = w := by
          by_cases hs0 : s.1 = 0
          · exact (h0 ((show z₁ = s from Fin.ext (by dsimp [z₁]; omega)) ▸ hsT)).elim
          · by_cases hs2 : s.1 = 2
            · exact (h2 ((show z₂ = s from Fin.ext (by dsimp [z₂]; omega)) ▸ hsT)).elim
            · exact Fin.ext (by dsimp [w]; omega)
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hv).2, hsw ▸ hsv⟩
      have hTI_le : TI.card ≤ k - 1 := by
        calc TI.card ≤ (I.filter (G.Adj w)).card := Finset.card_le_card hTI_sub
          _ = k - 1 := hdeg_all w (by simp [I, w])
      omega
    · -- `TS = {z₂}`: `TI ⊆ N_I(z₂)`.
      have hTS_eq1 : TS.card ≤ 1 := by
        calc TS.card ≤ ({z₂} : Finset (Fin (2 * k + 1))).card := Finset.card_le_card (fun v hv => by
              have hvT := (Finset.mem_filter.mp hv).1
              have hv3 := (Finset.mem_filter.mp hv).2
              by_cases hv0 : v.1 = 0
              · exact (h0 ((show z₁ = v from Fin.ext (by dsimp [z₁]; omega)) ▸ hvT)).elim
              · by_cases hv1 : v.1 = 1
                · exact (h1 ((show w = v from Fin.ext (by dsimp [w]; omega)) ▸ hvT)).elim
                · exact Finset.mem_singleton.mpr (Fin.ext (by dsimp [z₂]; omega)))
          _ = 1 := Finset.card_singleton z₂
      have hTI_sub : TI ⊆ I.filter (G.Adj z₂) := by
        intro v hv
        obtain ⟨s, hsTS, hsv⟩ := htouch_TS v hv z₂ (Finset.mem_filter.mpr ⟨h2, by dsimp [z₂]; omega⟩)
        have hsT := (Finset.mem_filter.mp hsTS).1
        have hs3 := (Finset.mem_filter.mp hsTS).2
        have hsz2 : s = z₂ := by
          by_cases hs0 : s.1 = 0
          · exact (h0 ((show z₁ = s from Fin.ext (by dsimp [z₁]; omega)) ▸ hsT)).elim
          · by_cases hs1 : s.1 = 1
            · exact (h1 ((show w = s from Fin.ext (by dsimp [w]; omega)) ▸ hsT)).elim
            · exact Fin.ext (by dsimp [z₂]; omega)
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hv).2, hsz2 ▸ hsv⟩
      have hTI_le : TI.card ≤ k - 1 := by
        calc TI.card ≤ (I.filter (G.Adj z₂)).card := Finset.card_le_card hTI_sub
          _ = k - 1 := hdeg_all z₂ (by simp [I, z₂])
      omega
    · -- `TS = ∅`: `T ⊆ I` is independent, so connected forces `T.card ≤ 1 ≤ k + 2`.
      have hT_le1 : T.card ≤ 1 := by
        by_contra hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
        obtain ⟨p⟩ := hT.1.preconnected ⟨a, ha⟩ ⟨b, hb⟩
        cases p with
        | nil => exact hab rfl
        | @cons _ y _ hay _ =>
          have hmemI : ∀ v ∈ T, v ∈ I := fun v hv => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
            by_contra hlt
            by_cases hv0 : v.1 = 0
            · exact h0 ((show z₁ = v from Fin.ext (by dsimp [z₁]; omega)) ▸ hv)
            · by_cases hv1 : v.1 = 1
              · exact h1 ((show w = v from Fin.ext (by dsimp [w]; omega)) ▸ hv)
              · exact h2 ((show z₂ = v from Fin.ext (by dsimp [z₂]; omega)) ▸ hv)
          exact hIind (hmemI a ha) (hmemI y.1 y.2) (G.ne_of_adj hay) hay
      omega
  exact ⟨hconn, htree, hIind, hdeg_all, by simp, by simp, hdisj_z12⟩

end DisjointMaxNbhd

/-! ### Part 2: All-`κ` `m = 1` Corona Structure, Cograph Quotient, Toughness, & Simultaneous 2-Matchings -/

section M1CoronaAndQuotient

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `I` is an `m = 1` independent set: `I` is independent and every vertex outside `I` has a
unique neighbor in `I`. -/
def IsM1MIS (G : SimpleGraph α) (I : Finset α) : Prop :=
  open scoped Classical in
  G.IsIndepSet (I : Set α) ∧ ∀ x : α, x ∉ I → (I.filter (G.Adj x)).card = 1

/-- The fiber `V_a` of `a ∈ I`: all vertices outside `I` adjacent to `a`. -/
noncomputable def m1Fiber (G : SimpleGraph α) (I : Finset α) (a : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun x => x ∉ I ∧ G.Adj x a)

/-- The fiber quotient graph `Q` on `{a : α // a ∈ I}`: two distinct `a, b ∈ I` are adjacent in
`Q` iff there is an edge between `m1Fiber G I a` and `m1Fiber G I b` in `G`. -/
def m1QuotientGraph (G : SimpleGraph α) (I : Finset α) : SimpleGraph {a : α // a ∈ I} where
  Adj a b := a ≠ b ∧ ∃ x ∈ m1Fiber G I a.1, ∃ y ∈ m1Fiber G I b.1, G.Adj x y
  symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hxy⟩ => ⟨hne.symm, y, hy, x, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The lifted vertex set in `G` corresponding to a connected component `C` of
`(m1QuotientGraph G I) - S_Q`: the union of `insert b.1 (m1Fiber G I b.1)` over all `b ∈ C`. -/
noncomputable def m1QuotCompUnion (G : SimpleGraph α) (I : Finset α)
    (S_Q : Finset {a : α // a ∈ I})
    (C : ((m1QuotientGraph G I).induce ((S_Q : Set {a : α // a ∈ I})ᶜ)).ConnectedComponent) :
    Finset α :=
  open scoped Classical in
  (Finset.univ.filter (fun b : {a : α // a ∈ I} =>
    ∃ hb : b ∉ S_Q,
      ((m1QuotientGraph G I).induce ((S_Q : Set {a : α // a ∈ I})ᶜ)).connectedComponentMk ⟨b, hb⟩ = C)).biUnion
    (fun b => insert b.1 (m1Fiber G I b.1))

private lemma mem_m1Fiber {G : SimpleGraph α} {I : Finset α} {a x : α} :
    x ∈ m1Fiber G I a ↔ x ∉ I ∧ G.Adj x a := by
  classical
  simp [m1Fiber]

private lemma m1_unique_fiber {G : SimpleGraph α} {I : Finset α} (hm1 : IsM1MIS G I)
    {x : α} (hx : x ∉ I) :
    ∃! a : α, a ∈ I ∧ x ∈ m1Fiber G I a := by
  classical
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (hm1.2 x hx)
  have ha_mem : a ∈ I.filter (G.Adj x) := ha_eq.symm ▸ Finset.mem_singleton_self a
  obtain ⟨haI, hxa⟩ := Finset.mem_filter.mp ha_mem
  refine ⟨a, ⟨haI, mem_m1Fiber.mpr ⟨hx, hxa⟩⟩, fun b ⟨hbI, hxb⟩ => ?_⟩
  have hb_mem : b ∈ I.filter (G.Adj x) := Finset.mem_filter.mpr ⟨hbI, (mem_m1Fiber.mp hxb).2⟩
  rw [ha_eq, Finset.mem_singleton] at hb_mem
  exact hb_mem

private lemma m1_fiber_disjoint {G : SimpleGraph α} {I : Finset α} (hm1 : IsM1MIS G I)
    {a b : α} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    Disjoint (m1Fiber G I a) (m1Fiber G I b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have hxNI : x ∉ I := (mem_m1Fiber.mp hxa).1
  obtain ⟨c, _, hc_uniq⟩ := m1_unique_fiber hm1 hxNI
  exact hab ((hc_uniq a ⟨ha, hxa⟩).trans (hc_uniq b ⟨hb, hxb⟩).symm)

/-- **Clique Fiber Lemma (`allKappa_m1_fiber_isClique`)**:
When `I` is a maximum independent set with `IsM1MIS G I`, every closed fiber
`insert a (m1Fiber G I a)` (`a ∈ I`) is a **clique** of `G`. -/
theorem allKappa_m1_fiber_isClique
    {G : SimpleGraph α} {I : Finset α}
    (hm1 : IsM1MIS G I)
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    {a : α} (ha : a ∈ I) :
    G.IsClique ((insert a (m1Fiber G I a) : Finset α) : Set α) := by
  intro u hu v hv huv
  simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
  rcases hu with rfl | huF <;> rcases hv with rfl | hvF
  · exact (huv rfl).elim
  · exact (mem_m1Fiber.mp hvF).2.symm
  · exact (mem_m1Fiber.mp huF).2
  · by_contra hnadj
    have huNI : u ∉ I := (mem_m1Fiber.mp huF).1
    have hvNI : v ∉ I := (mem_m1Fiber.mp hvF).1
    let J : Finset α := insert u (insert v (I.erase a))
    have hJind : G.IsIndepSet (J : Set α) := by
      intro x hx y hy hxy hadj
      simp only [J, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hx hy
      rcases hx with rfl | rfl | ⟨hxa, hxI⟩ <;> rcases hy with rfl | rfl | ⟨hya, hyI⟩
      · exact hxy rfl
      · exact hnadj hadj
      · exact hya ((m1_unique_fiber hm1 huNI).unique ⟨hyI, mem_m1Fiber.mpr ⟨huNI, hadj⟩⟩ ⟨ha, huF⟩)
      · exact hnadj hadj.symm
      · exact hxy rfl
      · exact hya ((m1_unique_fiber hm1 hvNI).unique ⟨hyI, mem_m1Fiber.mpr ⟨hvNI, hadj⟩⟩ ⟨ha, hvF⟩)
      · exact hxa ((m1_unique_fiber hm1 huNI).unique ⟨hxI, mem_m1Fiber.mpr ⟨huNI, hadj.symm⟩⟩ ⟨ha, huF⟩)
      · exact hxa ((m1_unique_fiber hm1 hvNI).unique ⟨hxI, mem_m1Fiber.mpr ⟨hvNI, hadj.symm⟩⟩ ⟨ha, hvF⟩)
      · exact hm1.1 hxI hyI hxy hadj
    have hJcard : J.card = I.card + 1 := by
      have hu_not : u ∉ insert v (I.erase a) := by
        simp only [Finset.mem_insert, Finset.mem_erase]
        rintro (rfl | ⟨_, hI⟩)
        · exact huv rfl
        · exact huNI hI
      have hv_not : v ∉ I.erase a := fun h => hvNI (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not,
        Finset.card_erase_of_mem ha]
      have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    have hle := hImax J hJind
    omega

/-- **Fiber Size Lower Bound (`allKappa_m1_fiber_card_ge`)**:
Whenever `2 ≤ I.card`, every fiber `m1Fiber G I a` (`a ∈ I`) separates `a` from the rest of `I`,
so `vertexConnectivity G ≤ (m1Fiber G I a).card` (hence `insert a (m1Fiber G I a)` has size
`≥ vertexConnectivity G + 1`). -/
theorem allKappa_m1_fiber_card_ge [Nontrivial α]
    {G : SimpleGraph α} {I : Finset α}
    (hm1 : IsM1MIS G I) (hI2 : 2 ≤ I.card) {a : α} (ha : a ∈ I) :
    vertexConnectivity G ≤ (m1Fiber G I a).card := by
  let S := m1Fiber G I a
  have haNS : a ∉ S := fun h => (mem_m1Fiber.mp h).1 ha
  obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (I.erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
  have hbI : b ∈ I := (Finset.mem_erase.mp hb_er).2
  have hbNS : b ∉ S := fun h => (mem_m1Fiber.mp h).1 hbI
  have hnc : ¬ (G.induce ((S : Set α)ᶜ)).Connected := by
    intro hconn
    obtain ⟨p⟩ := hconn ⟨a, haNS⟩ ⟨b, hbNS⟩
    cases p with
    | nil => exact hba rfl
    | @cons _ z _ haz _ =>
      by_cases hzI : z.1 ∈ I
      · exact hm1.1 ha hzI (G.ne_of_adj haz) haz
      · exact z.2 (mem_m1Fiber.mpr ⟨hzI, haz.symm⟩)
  exact vertexConnectivity_le_of_not_connected_compl hnc

/-- **All-`κ` Corona Fiber-Count Bound (`allKappa_m1_corona_fiber_bound`)**:
Under `IsM1MIS G I` and `largestInducedTreeSize G ≤ k + 2`, every induced tree `T₀` in `G - I`
meets at most `(k + 2) / 2` distinct fibers of `I` (attaching `a ∈ I` to each fiber hit in a
single vertex produces an induced tree of size `≥ 2 * (# fibers)`!). -/
theorem allKappa_m1_corona_fiber_bound
    {G : SimpleGraph α} {I : Finset α} {k : ℕ}
    (hm1 : IsM1MIS G I)
    (htree : largestInducedTreeSize G ≤ k + 2)
    {T₀ : Finset α} (hdisj : Disjoint T₀ I)
    (hT₀ : (G.induce (T₀ : Set α)).IsTree) :
    open scoped Classical in
    (I.filter (fun a => (T₀ ∩ m1Fiber G I a).Nonempty)).card ≤ (k + 2) / 2 := by
  classical
  let F := I.filter (fun a => (T₀ ∩ m1Fiber G I a).Nonempty)
  let F₁ := I.filter (fun a => (T₀ ∩ m1Fiber G I a).card = 1)
  let F₂ := I.filter (fun a => 2 ≤ (T₀ ∩ m1Fiber G I a).card)
  have hF_eq : F = F₁ ∪ F₂ := by
    ext a
    simp only [F, F₁, F₂, Finset.mem_union, Finset.mem_filter, ← Finset.card_pos]
    constructor
    · rintro ⟨haI, hpos⟩; by_cases h1 : (T₀ ∩ m1Fiber G I a).card = 1
      · exact Or.inl ⟨haI, h1⟩
      · exact Or.inr ⟨haI, by omega⟩
    · rintro (⟨haI, h1⟩ | ⟨haI, h2⟩) <;> exact ⟨haI, by omega⟩
  have hF_split : F.card = F₁.card + F₂.card := by
    have hd : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [hF_eq, Finset.card_union_of_disjoint hd]
  -- Every vertex of `T₀` lies in a unique fiber `m1Fiber G I a` (`a ∈ F`), so `T₀` partitions by `F`.
  have hT₀_eq : T₀ = F.biUnion (fun a => T₀ ∩ m1Fiber G I a) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter, F, Finset.mem_filter]
    constructor
    · intro hxT
      have hxNI : x ∉ I := Finset.disjoint_left.mp hdisj hxT
      obtain ⟨a, ⟨haI, hxa⟩, _⟩ := m1_unique_fiber hm1 hxNI
      exact ⟨a, ⟨haI, ⟨x, Finset.mem_inter.mpr ⟨hxT, hxa⟩⟩⟩, hxT, hxa⟩
    · rintro ⟨_, _, hxT, _⟩; exact hxT
  have hT₀_card : F₁.card + 2 * F₂.card ≤ T₀.card := by
    have hpw : Set.PairwiseDisjoint (F : Set α) (fun a => T₀ ∩ m1Fiber G I a) := by
      intro a ha b hb hab
      exact (m1_fiber_disjoint hm1 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hsum : T₀.card = ∑ a ∈ F, (T₀ ∩ m1Fiber G I a).card := by
      conv_lhs => rw [hT₀_eq]
      exact Finset.card_biUnion hpw
    have hd : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [hsum, hF_eq, Finset.sum_union hd]
    have h1 : F₁.card = ∑ a ∈ F₁, (T₀ ∩ m1Fiber G I a).card := by
      calc F₁.card = ∑ _a ∈ F₁, 1 := by simp
        _ = ∑ a ∈ F₁, (T₀ ∩ m1Fiber G I a).card :=
            Finset.sum_congr rfl (fun a ha => (Finset.mem_filter.mp ha).2.symm)
    have h2 : 2 * F₂.card ≤ ∑ a ∈ F₂, (T₀ ∩ m1Fiber G I a).card := by
      calc 2 * F₂.card = ∑ _a ∈ F₂, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ a ∈ F₂, (T₀ ∩ m1Fiber G I a).card :=
            Finset.sum_le_sum (fun a ha => (Finset.mem_filter.mp ha).2)
    omega
  -- Attach all `a ∈ F₁` to `T₀` one by one: each has a unique neighbor in `T₀` and `F₁ ⊆ I` is independent!
  have hTree_attach : ∀ S : Finset α, S ⊆ F₁ → (G.induce ((T₀ ∪ S : Finset α) : Set α)).IsTree := by
    intro S hSF
    induction S using Finset.induction_on with
    | empty => rw [Finset.union_empty]; exact hT₀
    | @insert a s has ih =>
      have hsF : s ⊆ F₁ := Finset.Subset.trans (Finset.subset_insert a s) hSF
      have haF : a ∈ F₁ := hSF (Finset.mem_insert_self a s)
      have haI : a ∈ I := (Finset.mem_filter.mp haF).1
      have ha1 : (T₀ ∩ m1Fiber G I a).card = 1 := (Finset.mem_filter.mp haF).2
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp ha1
      have hx_mem : x ∈ T₀ ∩ m1Fiber G I a := hx_eq.symm ▸ Finset.mem_singleton_self x
      have hxT : x ∈ T₀ := (Finset.mem_inter.mp hx_mem).1
      have hxa : G.Adj x a := (mem_m1Fiber.mp (Finset.mem_inter.mp hx_mem).2).2
      have haNT : a ∉ T₀ := fun h => Finset.disjoint_left.mp hdisj h haI
      have ha_not : a ∉ T₀ ∪ s := by simp [haNT, has]
      have hT_ins := isTree_induce_insert_of_unique_adj (ih hsF) ha_not
        (Finset.mem_union_left s hxT) hxa.symm (by
          intro w hw haw
          rcases Finset.mem_union.mp hw with hwT | hws
          · have hwNI : w ∉ I := Finset.disjoint_left.mp hdisj hwT
            have hw_in : w ∈ T₀ ∩ m1Fiber G I a :=
              Finset.mem_inter.mpr ⟨hwT, mem_m1Fiber.mpr ⟨hwNI, haw.symm⟩⟩
            rw [hx_eq, Finset.mem_singleton] at hw_in
            exact hw_in
          · exfalso
            have hwI : w ∈ I := (Finset.mem_filter.mp (hsF hws)).1
            exact hm1.1 haI hwI (G.ne_of_adj haw) haw)
      have heq : insert a (T₀ ∪ s) = T₀ ∪ insert a s := by
        ext z; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rwa [heq] at hT_ins
  have hT_full := hTree_attach F₁ Finset.Subset.rfl
  have hle := card_le_largestInducedTreeSize hT_full
  have hdisj_TF1 : Disjoint T₀ F₁ := hdisj.mono_right (Finset.filter_subset _ I)
  rw [Finset.card_union_of_disjoint hdisj_TF1] at hle
  change F.card ≤ (k + 2) / 2
  omega

/-! #### Minimum-Length Chordless Chain Helper & Quotient `P_m`-Freeness -/

private lemma m1_isChain_take {β : Type*} {R : β → β → Prop} :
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
        m1_isChain_take (n' + 1) (List.isChain_cons_cons.mp h).2⟩

private lemma m1_isChain_drop {β : Type*} {R : β → β → Prop} :
    ∀ {L : List β} (n : ℕ), L.IsChain R → (L.drop n).IsChain R
  | [], _, _ => by simp
  | L, 0, h => by simpa using h
  | [_], _ + 1, _ => by simp
  | _ :: b :: t, n + 1, h => by
    simp only [List.drop_succ_cons]
    exact m1_isChain_drop n (List.isChain_cons_cons.mp h).2

private lemma m1_exists_min_chordless_chain {β : Type*}
    (R : β → β → Prop) (PStart PEnd PVert : β → Prop)
    (hEx : ∃ (L : List β) (hL : L ≠ []),
      L.IsChain R ∧ PStart (L.head hL) ∧ PEnd (L.getLast hL) ∧ ∀ v ∈ L, PVert v) :
    ∃ (L : List β) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain R ∧ PStart (L.head hL) ∧ PEnd (L.getLast hL) ∧
      (∀ v ∈ L, PVert v) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬R L[i] L[j]) := by
  classical
  let Good (n : ℕ) : Prop :=
    ∃ (L : List β) (hL : L ≠ []),
      L.length = n ∧ L.IsChain R ∧ PStart (L.head hL) ∧ PEnd (L.getLast hL) ∧ ∀ v ∈ L, PVert v
  have hGood_ex : ∃ n, Good n := by
    obtain ⟨L, hL, hch, hs, he, hv⟩ := hEx
    exact ⟨L.length, L, hL, rfl, hch, hs, he, hv⟩
  let n₀ := Nat.find hGood_ex
  obtain ⟨L, hL, hlen, hch, hs, he, hv⟩ := Nat.find_spec hGood_ex
  have hmin : ∀ m < n₀, ¬Good m := fun m hm => Nat.find_min hGood_ex hm
  have hsplice : ∀ (k j : ℕ) (hk : 0 < k) (hkj : k ≤ j) (hj : j < L.length),
      R (L[k - 1]'(by omega)) (L[j]'hj) →
      Good ((L.take k ++ L.drop j).length) := by
    intro k j hk hkj hj hR
    let L1 := L.take k
    let L2 := L.drop j
    have hL1len : L1.length = k := by simp [L1]; omega
    have hL2len : L2.length = L.length - j := List.length_drop
    have hL1ne : L1 ≠ [] := by intro h; simp [h] at hL1len; omega
    have hL2ne : L2 ≠ [] := by intro h; simp [h] at hL2len; omega
    have hL12ne : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hL1ne L2
    have hL1last : L1.getLast hL1ne = L[k - 1]'(by omega) := by
      rw [List.getLast_eq_getElem hL1ne]; simp only [hL1len, L1, List.getElem_take]
    have hL2head : L2.head hL2ne = L[j]'hj := by
      rw [List.head_eq_getElem_zero hL2ne]; simp only [L2, List.getElem_drop, Nat.add_zero]
    have hch12 : (L1 ++ L2).IsChain R := by
      rw [List.isChain_append]
      refine ⟨m1_isChain_take k hch, m1_isChain_drop j hch, fun x hx y hy => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hL1ne] at hx
      rw [Option.mem_def, List.head?_eq_some_head hL2ne] at hy
      rw [← Option.some.inj hx, ← Option.some.inj hy, hL1last, hL2head]
      exact hR
    have hhead12 : (L1 ++ L2).head hL12ne = L.head hL := by
      rw [List.head_append_of_ne_nil hL1ne, List.head_eq_getElem_zero hL1ne,
        List.head_eq_getElem_zero hL]; simp [L1]
    have hlast12 : (L1 ++ L2).getLast hL12ne = L.getLast hL := by
      rw [List.getLast_append_of_ne_nil _ hL2ne, List.getLast_eq_getElem hL2ne,
        List.getLast_eq_getElem hL]
      simp only [hL2len, L2, List.getElem_drop]; congr 1; omega
    refine ⟨L1 ++ L2, hL12ne, rfl, hch12, hhead12 ▸ hs, hlast12 ▸ he, fun v hmem => ?_⟩
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hv v (List.mem_of_mem_take h1)
    · exact hv v (List.mem_of_mem_drop h2)
  have hnd : L.Nodup := by
    by_contra hnot
    have hex_dup : ∀ {M : List β}, ¬M.Nodup →
        ∃ (i j : ℕ) (hi : i < M.length) (hj : j < M.length), i < j ∧ M[i] = M[j] := by
      intro M
      induction M with
      | nil => intro h; exact (h List.nodup_nil).elim
      | cons a t ih =>
        intro h
        by_cases hat : a ∈ t
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hat
          exact ⟨0, j + 1, by simp, Nat.succ_lt_succ hj, Nat.zero_lt_succ j, rfl⟩
        · obtain ⟨i, j, hi, hj, hij, heq⟩ := ih (fun hnd => h (List.nodup_cons.mpr ⟨hat, hnd⟩))
          exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, Nat.succ_lt_succ hij, heq⟩
    obtain ⟨i, j, hi, hj, hij, heq⟩ := hex_dup hnot
    cases i with
    | zero =>
      let L' := L.drop j
      have hL'len : L'.length = L.length - j := List.length_drop
      have hL'ne : L' ≠ [] := by intro h; simp [h] at hL'len; omega
      have hL'head : L'.head hL'ne = L.head hL := by
        rw [List.head_eq_getElem_zero hL'ne, List.head_eq_getElem_zero hL]
        simp only [L', List.getElem_drop, Nat.add_zero]; exact heq.symm
      have hL'last : L'.getLast hL'ne = L.getLast hL := by
        rw [List.getLast_eq_getElem hL'ne, List.getLast_eq_getElem hL]
        simp only [L', List.getElem_drop, List.length_drop]; congr 1; omega
      exact hmin L'.length (by omega)
        ⟨L', hL'ne, rfl, m1_isChain_drop j hch, hL'head ▸ hs, hL'last ▸ he,
          fun v hmem => hv v (List.mem_of_mem_drop hmem)⟩
    | succ i' =>
      have hR : R (L[i']'(by omega)) (L[j]'hj) := by
        rw [← heq]; exact List.isChain_iff_getElem.mp hch i' hi
      have hlt : (L.take (i' + 1) ++ L.drop j).length < n₀ := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      exact hmin _ hlt (hsplice (i' + 1) j (by omega) (by omega) hj hR)
  have hnc : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬R L[i] L[j] := by
    intro i j hi hj hij hR
    have hlt : (L.take (i + 1) ++ L.drop j).length < n₀ := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    exact hmin _ hlt (hsplice (i + 1) j (by omega) (by omega) hj hR)
  exact ⟨L, hL, hnd, hch, hs, he, hv, hnc⟩

/-- **Quotient `P_m`-Freeness (`allKappa_m1_quotient_isPkFree`)**:
Under `IsM1MIS G I`, `hImax`, and `largestInducedTreeSize G ≤ k + 2`, the fiber quotient graph
`m1QuotientGraph G I` is `P_{(k + 2) / 2 + 1}`-free. -/
theorem allKappa_m1_quotient_isPkFree
    {G : SimpleGraph α} {I : Finset α} {k : ℕ}
    (hm1 : IsM1MIS G I)
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (htree : largestInducedTreeSize G ≤ k + 2) :
    IsPkFree (m1QuotientGraph G I) ((k + 2) / 2 + 1) := by
  classical
  set m := (k + 2) / 2 + 1
  intro f hfinj hfadj
  have hm1_pos : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by
    by_cases hk0 : (k + 2) / 2 = 0
    · omega
    · omega
  -- Build a `G.Adj`-chain in `⋃ i, m1Fiber G I (f i).1` from fiber `0` to fiber `m - 1`.
  have hbuild : ∀ (r : ℕ) (hr : r < m),
      ∃ (L : List α) (hL : L ≠ []),
        L.IsChain G.Adj ∧
        L.head hL ∈ m1Fiber G I (f ⟨0, by omega⟩).1 ∧
        L.getLast hL ∈ m1Fiber G I (f ⟨r, hr⟩).1 ∧
        ∀ v ∈ L, ∃ i : Fin m, v ∈ m1Fiber G I (f i).1 := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hadj01 : (m1QuotientGraph G I).Adj (f ⟨0, hr⟩) (f ⟨1, by omega⟩) :=
        (hfadj ⟨0, hr⟩ ⟨1, by omega⟩).mpr (Or.inl rfl)
      obtain ⟨_, x₀, hx₀, _, _, _⟩ := hadj01
      exact ⟨[x₀], List.cons_ne_nil x₀ [], List.isChain_singleton x₀,
        by simpa using hx₀, by simpa using hx₀,
        fun v hv => ⟨⟨0, hr⟩, by simpa [List.mem_singleton.mp hv] using hx₀⟩⟩
    | succ r ih =>
      intro hr
      obtain ⟨L, hL, hLch, hLh, hLl, hLv⟩ := ih (by omega)
      have hadj : (m1QuotientGraph G I).Adj (f ⟨r, by omega⟩) (f ⟨r + 1, hr⟩) :=
        (hfadj ⟨r, by omega⟩ ⟨r + 1, hr⟩).mpr (Or.inl rfl)
      obtain ⟨_, x, hx, y, hy, hxy⟩ := hadj
      let u := L.getLast hL
      have hu : u ∈ m1Fiber G I (f ⟨r, by omega⟩).1 := hLl
      have hcl : G.IsClique ((insert (f ⟨r, by omega⟩).1 (m1Fiber G I (f ⟨r, by omega⟩).1) : Finset α) : Set α) :=
        allKappa_m1_fiber_isClique hm1 hImax (f ⟨r, by omega⟩).2
      by_cases hux : u = x
      · let L' := L ++ [y]
        have hL'ne : L' ≠ [] := List.append_ne_nil_of_left_ne_nil hL [y]
        have hL'ch : L'.IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hLch, List.isChain_singleton y, fun a ha b hb => ?_⟩
          rw [Option.mem_def, List.getLast?_eq_some_getLast hL] at ha
          rw [Option.mem_def, List.head?_eq_some_head (List.cons_ne_nil y [])] at hb
          rw [← Option.some.inj ha, ← Option.some.inj hb]
          change G.Adj u y
          rw [hux]; exact hxy
        refine ⟨L', hL'ne, hL'ch, by rw [List.head_append_of_ne_nil hL]; exact hLh,
          by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil y []), List.getLast_singleton]; exact hy,
          fun v hv => ?_⟩
        rcases List.mem_append.mp hv with hvL | hvy
        · exact hLv v hvL
        · rw [List.mem_singleton.mp hvy]; exact ⟨⟨r + 1, hr⟩, hy⟩
      · have hux_adj : G.Adj u x :=
          hcl (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hx) hux
        let L' := L ++ [x, y]
        have hL'ne : L' ≠ [] := List.append_ne_nil_of_left_ne_nil hL [x, y]
        have hL'ch : L'.IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hLch, List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton y⟩, fun a ha b hb => ?_⟩
          rw [Option.mem_def, List.getLast?_eq_some_getLast hL] at ha
          rw [Option.mem_def, List.head?_eq_some_head (List.cons_ne_nil x [y])] at hb
          rw [← Option.some.inj ha, ← Option.some.inj hb]; exact hux_adj
        refine ⟨L', hL'ne, hL'ch, by rw [List.head_append_of_ne_nil hL]; exact hLh,
          by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x [y])]; simpa using hy,
          fun v hv => ?_⟩
        rcases List.mem_append.mp hv with hvL | hvxy
        · exact hLv v hvL
        · rcases List.mem_cons.mp hvxy with rfl | hvy
          · exact ⟨⟨r, by omega⟩, hx⟩
          · rw [List.mem_singleton.mp hvy]; exact ⟨⟨r + 1, hr⟩, hy⟩
  obtain ⟨P, hPne, hPnd, hPch, hPh, hPl, hPv, hPnc⟩ :=
    m1_exists_min_chordless_chain G.Adj
      (fun v => v ∈ m1Fiber G I (f ⟨0, by omega⟩).1)
      (fun v => v ∈ m1Fiber G I (f ⟨m - 1, by omega⟩).1)
      (fun v => ∃ i : Fin m, v ∈ m1Fiber G I (f i).1)
      (hbuild (m - 1) (by omega))
  -- `T₀ := P.toFinset` is an induced tree disjoint from `I`.
  have hT₀ : (G.induce ((P.toFinset : Finset α) : Set α)).IsTree :=
    isTree_induce_of_chordless_chain P hPne hPnd hPch hPnc
  have hdisj : Disjoint P.toFinset I := by
    rw [Finset.disjoint_left]
    intro v hvP hvI
    obtain ⟨i, hvi⟩ := hPv v (List.mem_toFinset.mp hvP)
    exact (mem_m1Fiber.mp hvi).1 hvI
  -- Discrete IVT: `P` must visit every fiber `f j` (`j : Fin m`).
  let idxOf (v : α) : ℕ :=
    if h : ∃ i : Fin m, v ∈ m1Fiber G I (f i).1 then h.choose.1 else 0
  have hidx_mem : ∀ v ∈ P, ∃ h : idxOf v < m, v ∈ m1Fiber G I (f ⟨idxOf v, h⟩).1 := by
    intro v hv
    have hex := hPv v hv
    refine ⟨by simp [idxOf, hex], ?_⟩
    simpa [idxOf, hex] using hex.choose_spec
  have hidx_eq : ∀ v (i : Fin m), v ∈ m1Fiber G I (f i).1 → idxOf v = i.1 := by
    intro v i hvi
    have hex : ∃ j : Fin m, v ∈ m1Fiber G I (f j).1 := ⟨i, hvi⟩
    simp only [idxOf, hex, ↓reduceDIte]
    have h1 := hex.choose_spec
    have huniq := (m1_unique_fiber hm1 (mem_m1Fiber.mp hvi).1).unique
      ⟨(f hex.choose).2, h1⟩ ⟨(f i).2, hvi⟩
    exact congrArg Fin.val (hfinj (Subtype.ext huniq))
  have hidx_step : ∀ (t : ℕ) (ht : t + 1 < P.length),
      idxOf (P[t + 1]'ht) ≤ idxOf (P[t]'(by omega)) + 1 := by
    intro t ht
    obtain ⟨h1, hm1v⟩ := hidx_mem (P[t]'(by omega)) (List.getElem_mem (by omega))
    obtain ⟨h2, hm2v⟩ := hidx_mem (P[t + 1]'ht) (List.getElem_mem ht)
    have hadj_G : G.Adj (P[t]'(by omega)) (P[t + 1]'ht) := List.isChain_iff_getElem.mp hPch t ht
    by_cases heq : idxOf (P[t]'(by omega)) = idxOf (P[t + 1]'ht)
    · omega
    · have hne_f : f ⟨idxOf (P[t]'(by omega)), h1⟩ ≠ f ⟨idxOf (P[t + 1]'ht), h2⟩ :=
        fun h => heq (congrArg Fin.val (hfinj h))
      have hQadj : (m1QuotientGraph G I).Adj
          (f ⟨idxOf (P[t]'(by omega)), h1⟩) (f ⟨idxOf (P[t + 1]'ht), h2⟩) :=
        ⟨hne_f, _, hm1v, _, hm2v, hadj_G⟩
      rcases (hfadj _ _).mp hQadj with h | h <;> dsimp at h <;> omega
  have hall_hit : ∀ j : Fin m, (f j).1 ∈ I.filter (fun a => (P.toFinset ∩ m1Fiber G I a).Nonempty) := by
    intro j
    let S_j : Finset (Fin P.length) := Finset.univ.filter (fun t => j.1 ≤ idxOf (P[t.1]'t.2))
    have hPlen_pos : 0 < P.length := List.length_pos_of_ne_nil hPne
    have hSj_ne : S_j.Nonempty := by
      refine ⟨⟨P.length - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hlast_eq : P[P.length - 1]'(by omega) = P.getLast hPne := (List.getLast_eq_getElem hPne).symm
      rw [hlast_eq, hidx_eq _ ⟨m - 1, by omega⟩ hPl]
      dsimp; omega
    let t₀ := S_j.min' hSj_ne
    have ht₀_ge : j.1 ≤ idxOf (P[t₀.1]'t₀.2) := (Finset.mem_filter.mp (Finset.min'_mem S_j hSj_ne)).2
    have ht₀_eq : idxOf (P[t₀.1]'t₀.2) = j.1 := by
      by_cases h0 : t₀.1 = 0
      · have hhead_eq : P[t₀.1]'t₀.2 = P.head hPne := by
          rw [List.head_eq_getElem_zero hPne]; congr 1
        rw [hhead_eq, hidx_eq _ ⟨0, by omega⟩ hPh] at ht₀_ge ⊢
        dsimp at ht₀_ge ⊢; omega
      · have hprev_not : (⟨t₀.1 - 1, by omega⟩ : Fin P.length) ∉ S_j := by
          intro hmem
          have hle := Finset.min'_le S_j _ hmem
          have : t₀.1 ≤ t₀.1 - 1 := hle
          omega
        have hprev_lt : idxOf (P[t₀.1 - 1]'(by omega)) < j.1 := by
          by_contra hge
          exact hprev_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        have hstep := hidx_step (t₀.1 - 1) (by omega)
        have hPeq : P[t₀.1]'t₀.2 = P[t₀.1 - 1 + 1]'(by omega) := by congr 1; omega
        rw [hPeq] at ht₀_ge ⊢
        omega
    obtain ⟨h1, hm1v⟩ := hidx_mem (P[t₀.1]'t₀.2) (List.getElem_mem t₀.2)
    have hfin_eq : (⟨idxOf (P[t₀.1]'t₀.2), h1⟩ : Fin m) = j := Fin.ext ht₀_eq
    rw [hfin_eq] at hm1v
    exact Finset.mem_filter.mpr ⟨(f j).2,
      ⟨P[t₀.1]'t₀.2, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem t₀.2), hm1v⟩⟩⟩
  have hcard_ge : m ≤ (I.filter (fun a => (P.toFinset ∩ m1Fiber G I a).Nonempty)).card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ ≤ (I.filter (fun a => (P.toFinset ∩ m1Fiber G I a).Nonempty)).card :=
          Finset.card_le_card_of_injOn (fun j : Fin m => (f j).1) (fun j _ => hall_hit j)
            (fun a _ b _ h => hfinj (Subtype.ext h))
  have hbound := allKappa_m1_corona_fiber_bound hm1 htree hdisj hT₀
  omega

/-- **Cograph (`P₄`-Free) Quotient Theorem for `k ∈ {4, 5}` (`allKappa_m1_quotient_isP4Free_k4_k5`)**:
For `k ≤ 5` (in particular `k = 4` or `k = 5`), under `IsM1MIS G I`, `hImax`, and
`largestInducedTreeSize G ≤ k + 2`, the fiber quotient graph `m1QuotientGraph G I` is `P₄`-free
(a cograph)! -/
theorem allKappa_m1_quotient_isP4Free_k4_k5
    {G : SimpleGraph α} {I : Finset α} {k : ℕ}
    (hk5 : k ≤ 5)
    (hm1 : IsM1MIS G I)
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (htree : largestInducedTreeSize G ≤ k + 2) :
    IsP4Free (m1QuotientGraph G I) := by
  have hp4 : IsPkFree (m1QuotientGraph G I) 4 :=
    allKappa_m1_quotient_isPkFree (k := 5) hm1 hImax (by omega)
  intro v₀ v₁ v₂ v₃ h01 h12 h23 hn02 hn03 hn13
  by_contra h
  push Not at h
  obtain ⟨hne02, hne03, hne13⟩ := h
  have hne01 : v₀ ≠ v₁ := (m1QuotientGraph G I).ne_of_adj h01
  have hne12 : v₁ ≠ v₂ := (m1QuotientGraph G I).ne_of_adj h12
  have hne23 : v₂ ≠ v₃ := (m1QuotientGraph G I).ne_of_adj h23
  let f : Fin 4 → {a : α // a ∈ I} := fun i =>
    match i.1 with
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
    | _ => v₃
  have hn20 : ¬ (m1QuotientGraph G I).Adj v₂ v₀ := fun h => hn02 h.symm
  have hn30 : ¬ (m1QuotientGraph G I).Adj v₃ v₀ := fun h => hn03 h.symm
  have hn31 : ¬ (m1QuotientGraph G I).Adj v₃ v₁ := fun h => hn13 h.symm
  refine hp4 f ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact (hne01 hij).elim | exact (hne01 hij.symm).elim
      | exact (hne02 hij).elim | exact (hne02 hij.symm).elim
      | exact (hne03 hij).elim | exact (hne03 hij.symm).elim
      | exact (hne12 hij).elim | exact (hne12 hij.symm).elim
      | exact (hne13 hij).elim | exact (hne13 hij.symm).elim
      | exact (hne23 hij).elim | exact (hne23 hij.symm).elim
  · intro i j
    fin_cases i <;> fin_cases j
    all_goals simp [f, h01, h01.symm, h12, h12.symm, h23, h23.symm,
      hn02, hn03, hn13, hn20, hn30, hn31]

/-! #### Core `m = 1` Component-Neighborhood Bounds, Toughness, & Simultaneous 2-Matchings -/

/-- For any vertex cut `S ⊆ V(G)` of an `m = 1` graph with clique fibers and `tree(G) ≤ k + 2`:
1. Every `x ∈ S ∩ I` touches at most `1` component of `G - S`.
2. Every `x ∈ S \ I` (say `x ∈ m1Fiber G I a`) touches at most `k / 2` components disjoint from
   `insert a (m1Fiber G I a)`, and at most `1` component meeting `insert a (m1Fiber G I a)`.
   Hence `(compNbhd G S x).card ≤ k / 2 + 1` always, and `≤ k / 2` whenever
   `insert a (m1Fiber G I a) ⊆ S`. -/
private lemma m1_compNbhd_bounds
    {G : SimpleGraph α} {I : Finset α} {k : ℕ}
    (hm1 : IsM1MIS G I)
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (htree : largestInducedTreeSize G ≤ k + 2)
    (S : Finset α) :
    (∀ x ∈ S, x ∈ I → (compNbhd G S x).card ≤ 1) ∧
    (∀ x ∈ S, x ∉ I → (compNbhd G S x).card ≤ k / 2 + 1) ∧
    (∀ x ∈ S, ∀ a ∈ I, x ∈ m1Fiber G I a → insert a (m1Fiber G I a) ⊆ S →
      (compNbhd G S x).card ≤ k / 2) := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let Comp := H.ConnectedComponent
  have hcl : ∀ a ∈ I, G.IsClique ((insert a (m1Fiber G I a) : Finset α) : Set α) :=
    fun a ha => allKappa_m1_fiber_isClique hm1 hImax ha
  -- Part 1: `x ∈ S ∩ I` only has neighbors in the clique `m1Fiber G I x`, so touches `≤ 1` component.
  have hI_le1 : ∀ x ∈ S, x ∈ I → (compNbhd G S x).card ≤ 1 := by
    intro x _ hxI
    refine Finset.card_le_one.mpr ?_
    intro C₁ hC₁ C₂ hC₂
    obtain ⟨v₁, hv₁C, hxv₁⟩ := mem_compNbhd.mp hC₁
    obtain ⟨v₂, hv₂C, hxv₂⟩ := mem_compNbhd.mp hC₂
    have hv₁NI : v₁.1 ∉ I := fun h => hm1.1 hxI h (G.ne_of_adj hxv₁) hxv₁
    have hv₂NI : v₂.1 ∉ I := fun h => hm1.1 hxI h (G.ne_of_adj hxv₂) hxv₂
    have hv₁F : v₁.1 ∈ insert x (m1Fiber G I x) := Finset.mem_insert_of_mem (mem_m1Fiber.mpr ⟨hv₁NI, hxv₁.symm⟩)
    have hv₂F : v₂.1 ∈ insert x (m1Fiber G I x) := Finset.mem_insert_of_mem (mem_m1Fiber.mpr ⟨hv₂NI, hxv₂.symm⟩)
    rw [← hv₁C, ← hv₂C]
    by_cases heq : v₁ = v₂
    · rw [heq]
    · have hadj : H.Adj v₁ v₂ := hcl x hxI hv₁F hv₂F (fun h => heq (Subtype.ext h))
      exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  -- Core corona subdivided-star bound for `x ∈ S \ I`, `x ∈ m1Fiber G I a`.
  have hnonI_core : ∀ x ∈ S, ∀ a ∈ I, x ∈ m1Fiber G I a →
      let M_B := (compNbhd G S x).filter (fun C =>
        ∀ v : ↥((S : Set α)ᶜ), H.connectedComponentMk v = C → v.1 ∉ insert a (m1Fiber G I a))
      M_B.card ≤ k / 2 ∧ (compNbhd G S x \ M_B).card ≤ 1 := by
    intro x hxS a haI hxF
    let M_B := (compNbhd G S x).filter (fun C =>
      ∀ v : ↥((S : Set α)ᶜ), H.connectedComponentMk v = C → v.1 ∉ insert a (m1Fiber G I a))
    have hTypeA_le1 : (compNbhd G S x \ M_B).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro C₁ hC₁ C₂ hC₂
      have h1 : ¬ ∀ v : ↥((S : Set α)ᶜ), H.connectedComponentMk v = C₁ → v.1 ∉ insert a (m1Fiber G I a) := by
        intro hall
        exact (Finset.mem_sdiff.mp hC₁).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hC₁).1, hall⟩)
      have h2 : ¬ ∀ v : ↥((S : Set α)ᶜ), H.connectedComponentMk v = C₂ → v.1 ∉ insert a (m1Fiber G I a) := by
        intro hall
        exact (Finset.mem_sdiff.mp hC₂).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hC₂).1, hall⟩)
      push Not at h1 h2
      obtain ⟨v₁, hv₁C, hv₁F⟩ := h1
      obtain ⟨v₂, hv₂C, hv₂F⟩ := h2
      rw [← hv₁C, ← hv₂C]
      by_cases heq : v₁ = v₂
      · rw [heq]
      · have hadj : H.Adj v₁ v₂ := hcl a haI hv₁F hv₂F (fun h => heq (Subtype.ext h))
        exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    -- For each `C ∈ M_B`, choose `y_C ∈ C` adj to `x`, and its unique fiber center `b_C ∈ I`.
    have hpick : ∀ C ∈ M_B, ∃ (y : ↥((S : Set α)ᶜ)) (b : α),
        H.connectedComponentMk y = C ∧ G.Adj x y.1 ∧ b ∈ I ∧ b ≠ a ∧ y.1 ∈ m1Fiber G I b := by
      intro C hC
      obtain ⟨hCx, hdisjA⟩ := Finset.mem_filter.mp hC
      obtain ⟨y, hyC, hxy⟩ := mem_compNbhd.mp hCx
      have hyNotA : y.1 ∉ insert a (m1Fiber G I a) := hdisjA y hyC
      have hyNI : y.1 ∉ I := by
        intro hyI
        have hya : y.1 = a := (m1_unique_fiber hm1 (mem_m1Fiber.mp hxF).1).unique
          ⟨hyI, mem_m1Fiber.mpr ⟨(mem_m1Fiber.mp hxF).1, hxy⟩⟩ ⟨haI, hxF⟩
        exact hyNotA (hya.symm ▸ Finset.mem_insert_self a _)
      obtain ⟨b, ⟨hbI, hyb⟩, _⟩ := m1_unique_fiber hm1 hyNI
      have hba : b ≠ a := fun h => hyNotA (Finset.mem_insert_of_mem (h ▸ hyb))
      exact ⟨y, b, hyC, hxy, hbI, hba, hyb⟩
    let yOf (C : Comp) : α := if h : C ∈ M_B then (hpick C h).choose.1 else x
    let bOf (C : Comp) : α := if h : C ∈ M_B then (hpick C h).choose_spec.choose else a
    have hspec : ∀ {C : Comp} (hC : C ∈ M_B),
        ∃ hyNS : yOf C ∉ S,
          H.connectedComponentMk ⟨yOf C, hyNS⟩ = C ∧ G.Adj x (yOf C) ∧
          bOf C ∈ I ∧ bOf C ≠ a ∧ yOf C ∈ m1Fiber G I (bOf C) := by
      intro C hC
      have hs := (hpick C hC).choose_spec.choose_spec
      have hyNS : yOf C ∉ S := by
        dsimp only [yOf]
        split_ifs
        exact (hpick C hC).choose.2
      refine ⟨hyNS, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [yOf, hC] using hs.1
      · simpa [yOf, hC] using hs.2.1
      · simpa [bOf, hC] using hs.2.2.1
      · simpa [bOf, hC] using hs.2.2.2.1
      · simpa [yOf, bOf, hC] using hs.2.2.2.2
    have hcomp_sep : ∀ (u v : ↥((S : Set α)ᶜ)),
        H.connectedComponentMk u ≠ H.connectedComponentMk v → u.1 ≠ v.1 ∧ ¬ G.Adj u.1 v.1 := by
      intro u v hne
      refine ⟨fun h => hne (congrArg H.connectedComponentMk (Subtype.ext h)), fun hadj => ?_⟩
      exact hne (SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj u v from hadj).reachable)
    have hy_inj : Set.InjOn yOf (M_B : Set Comp) := by
      intro C₁ hC₁ C₂ hC₂ heq
      by_contra hne
      obtain ⟨hy1, hmk1, _, _, _, _⟩ := hspec hC₁
      obtain ⟨hy2, hmk2, _, _, _, _⟩ := hspec hC₂
      exact (hcomp_sep ⟨yOf C₁, hy1⟩ ⟨yOf C₂, hy2⟩ (by rw [hmk1, hmk2]; exact hne)).1 heq
    have hb_inj : Set.InjOn bOf (M_B : Set Comp) := by
      intro C₁ hC₁ C₂ hC₂ heq
      by_contra hne
      obtain ⟨hy1, hmk1, _, hb1I, _, hy1F⟩ := hspec hC₁
      obtain ⟨hy2, hmk2, _, hb2I, _, hy2F⟩ := hspec hC₂
      have hy2F' : yOf C₂ ∈ m1Fiber G I (bOf C₁) := heq ▸ hy2F
      have hsep := hcomp_sep ⟨yOf C₁, hy1⟩ ⟨yOf C₂, hy2⟩ (by rw [hmk1, hmk2]; exact hne)
      exact hsep.2 (hcl (bOf C₁) hb1I (Finset.mem_insert_of_mem hy1F) (Finset.mem_insert_of_mem hy2F') hsep.1)
    let Y : Finset α := M_B.image yOf
    let B : Finset α := M_B.image bOf
    have hYcard : Y.card = M_B.card := Finset.card_image_of_injOn hy_inj
    have hBcard : B.card = M_B.card := Finset.card_image_of_injOn hb_inj
    have hstar_leaves_ind : G.IsIndepSet ((insert a Y : Finset α) : Set α) := by
      intro u hu v hv huv hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | huY <;> rcases hv with rfl | hvY
      · exact huv rfl
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hvY
        obtain ⟨_, _, _, hbI, hba, hyF⟩ := hspec hC
        exact hba ((m1_unique_fiber hm1 (mem_m1Fiber.mp hyF).1).unique
          ⟨hbI, hyF⟩ ⟨haI, mem_m1Fiber.mpr ⟨(mem_m1Fiber.mp hyF).1, hadj.symm⟩⟩)
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp huY
        obtain ⟨_, _, _, hbI, hba, hyF⟩ := hspec hC
        exact hba ((m1_unique_fiber hm1 (mem_m1Fiber.mp hyF).1).unique
          ⟨hbI, hyF⟩ ⟨haI, mem_m1Fiber.mpr ⟨(mem_m1Fiber.mp hyF).1, hadj⟩⟩)
      · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp huY
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hvY
        have hCne : C₁ ≠ C₂ := fun h => huv (congrArg yOf h)
        obtain ⟨hy1, hmk1, _, _, _, _⟩ := hspec hC₁
        obtain ⟨hy2, hmk2, _, _, _, _⟩ := hspec hC₂
        exact (hcomp_sep ⟨yOf C₁, hy1⟩ ⟨yOf C₂, hy2⟩ (by rw [hmk1, hmk2]; exact hCne)).2 hadj
    have hT_star : (G.induce ((insert x (insert a Y) : Finset α) : Set α)).IsTree :=
      isTree_induce_star x (insert a Y) (fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hvY
        · exact (mem_m1Fiber.mp hxF).2
        · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hvY; exact (hspec hC).2.2.1)
        hstar_leaves_ind
    -- Attach `bOf C` (`C ∈ M_B`) one by one to `yOf C`.
    have hT_attach : ∀ K : Finset Comp, K ⊆ M_B →
        (G.induce (((insert x (insert a Y)) ∪ K.image bOf : Finset α) : Set α)).IsTree := by
      intro K hKM
      induction K using Finset.induction_on with
      | empty => rw [Finset.image_empty, Finset.union_empty]; exact hT_star
      | @insert C K' hCK' ih =>
        have hK'M : K' ⊆ M_B := Finset.Subset.trans (Finset.subset_insert C K') hKM
        have hCM : C ∈ M_B := hKM (Finset.mem_insert_self C K')
        obtain ⟨_, _, _, hbI, hba, hyF⟩ := hspec hCM
        have hb_not_x : bOf C ≠ x := fun h => (mem_m1Fiber.mp hxF).1 (h ▸ hbI)
        have hb_not_Y : bOf C ∉ Y := by
          intro hmem; obtain ⟨C', hC', heq⟩ := Finset.mem_image.mp hmem
          exact (mem_m1Fiber.mp (hspec hC').2.2.2.2.2).1 (heq ▸ hbI)
        have hb_not_K' : bOf C ∉ K'.image bOf := by
          intro hmem; obtain ⟨C', hC', heq⟩ := Finset.mem_image.mp hmem
          exact hCK' ((hb_inj (hK'M hC') hCM heq) ▸ hC')
        have hb_not : bOf C ∉ insert x (insert a Y) ∪ K'.image bOf := by
          simp [hb_not_x, hba, hb_not_Y, hb_not_K']
        have hy_mem : yOf C ∈ insert x (insert a Y) ∪ K'.image bOf :=
          Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨C, hCM, rfl⟩)))
        have hT_ins := isTree_induce_insert_of_unique_adj (ih hK'M) hb_not hy_mem
          (mem_m1Fiber.mp hyF).2.symm (by
            intro w hw hbw
            simp only [Finset.mem_union, Finset.mem_insert] at hw
            rcases hw with (rfl | rfl | hwY) | hwB
            · exact (hba ((m1_unique_fiber hm1 (mem_m1Fiber.mp hxF).1).unique
                ⟨hbI, mem_m1Fiber.mpr ⟨(mem_m1Fiber.mp hxF).1, hbw.symm⟩⟩ ⟨haI, hxF⟩)).elim
            · exact (hm1.1 hbI haI hba hbw).elim
            · obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hwY
              obtain ⟨_, _, _, hb'I, _, hy'F⟩ := hspec hC'
              have hb_eq : bOf C = bOf C' :=
                (m1_unique_fiber hm1 (mem_m1Fiber.mp hy'F).1).unique
                  ⟨hbI, mem_m1Fiber.mpr ⟨(mem_m1Fiber.mp hy'F).1, hbw.symm⟩⟩ ⟨hb'I, hy'F⟩
              rw [hb_inj hCM hC' hb_eq]
            · obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hwB
              exact (hm1.1 hbI (hspec (hK'M hC')).2.2.2.1 (G.ne_of_adj hbw) hbw).elim)
        have heq : insert (bOf C) (insert x (insert a Y) ∪ K'.image bOf) =
            insert x (insert a Y) ∪ (insert C K').image bOf := by
          rw [Finset.image_insert]; ext z; simp only [Finset.mem_insert, Finset.mem_union]; tauto
        rwa [heq] at hT_ins
    have hT_full := hT_attach M_B Finset.Subset.rfl
    have hle := card_le_largestInducedTreeSize hT_full
    have hx_not : x ∉ insert a Y := by
      simp only [Finset.mem_insert]
      rintro (rfl | hxY)
      · exact (mem_m1Fiber.mp hxF).1 haI
      · obtain ⟨C, hC, heq⟩ := Finset.mem_image.mp hxY
        exact (hspec hC).1 (heq ▸ hxS)
    have ha_not_Y : a ∉ Y := by
      intro haY; obtain ⟨C, hC, heq⟩ := Finset.mem_image.mp haY
      exact (mem_m1Fiber.mp (hspec hC).2.2.2.2.2).1 (heq ▸ haI)
    have hdisj_B : Disjoint (insert x (insert a Y)) B := by
      rw [Finset.disjoint_right]
      intro v hvB hvL
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hvB
      obtain ⟨_, _, _, hbI, hba, _⟩ := hspec hC
      simp only [Finset.mem_insert] at hvL
      rcases hvL with h1 | h2 | hvY
      · exact (mem_m1Fiber.mp hxF).1 (h1 ▸ hbI)
      · exact hba h2
      · obtain ⟨C', hC', heq⟩ := Finset.mem_image.mp hvY
        exact (mem_m1Fiber.mp (hspec hC').2.2.2.2.2).1 (heq ▸ hbI)
    rw [Finset.card_union_of_disjoint hdisj_B, Finset.card_insert_of_notMem hx_not,
      Finset.card_insert_of_notMem ha_not_Y, hYcard, hBcard] at hle
    exact ⟨show M_B.card ≤ k / 2 by omega, hTypeA_le1⟩
  refine ⟨hI_le1, ?_, ?_⟩
  · intro x hxS hxNI
    obtain ⟨a, ⟨haI, hxF⟩, _⟩ := m1_unique_fiber hm1 hxNI
    obtain ⟨hMB, hA⟩ := hnonI_core x hxS a haI hxF
    have hsub : (compNbhd G S x).filter (fun C =>
        ∀ v : ↥((S : Set α)ᶜ), H.connectedComponentMk v = C → v.1 ∉ insert a (m1Fiber G I a)) ⊆
        compNbhd G S x := Finset.filter_subset _ _
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  · intro x hxS a haI hxF hclSub
    obtain ⟨hMB, _⟩ := hnonI_core x hxS a haI hxF
    have heq : (compNbhd G S x).filter (fun C =>
        ∀ v : ↥((S : Set α)ᶜ), H.connectedComponentMk v = C → v.1 ∉ insert a (m1Fiber G I a)) =
        compNbhd G S x := by
      rw [Finset.filter_eq_self]
      intro C _ v _ hvF
      exact v.2 (hclSub hvF)
    rwa [heq] at hMB

omit [DecidableEq α] in
/-- Every component of `G - S` (when `c(G - S) ≥ 2`) has at least `vertexConnectivity G`
neighbors in `S`. -/
private lemma m1_comp_nb_ge_kappa [Nontrivial α]
    {G : SimpleGraph α} {S : Finset α}
    (hu2 : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (C : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    open scoped Classical in
    vertexConnectivity G ≤ (S.filter (fun x => adjComp G S x C)).card := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  have hfin : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcard : Fintype.card H.ConnectedComponent = Nat.card H.ConnectedComponent :=
    (Nat.card_eq_fintype_card (α := H.ConnectedComponent)).symm
  have hu2' : 2 ≤ Nat.card H.ConnectedComponent := hu2
  have : Nontrivial H.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨C', hC'ne⟩ := exists_ne C
  obtain ⟨v, hv⟩ := Quot.exists_rep C
  obtain ⟨v', hv'⟩ := Quot.exists_rep C'
  let T := S.filter (fun x => adjComp G S x C)
  have hTS : T ⊆ S := Finset.filter_subset _ S
  have hvT : v.1 ∈ ((T : Set α)ᶜ) := fun h => v.2 (hTS h)
  have hv'T : v'.1 ∈ ((T : Set α)ᶜ) := fun h => v'.2 (hTS h)
  have hnc : ¬ (G.induce ((T : Set α)ᶜ)).Connected := by
    intro hconn
    obtain ⟨p⟩ := hconn ⟨v.1, hvT⟩ ⟨v'.1, hv'T⟩
    have hstay : ∀ {a b : ↥((T : Set α)ᶜ)}, (G.induce ((T : Set α)ᶜ)).Walk a b →
        ∀ ha : a.1 ∈ ((S : Set α)ᶜ), H.connectedComponentMk ⟨a.1, ha⟩ = C →
        ∃ hb : b.1 ∈ ((S : Set α)ᶜ), H.connectedComponentMk ⟨b.1, hb⟩ = C := by
      intro a b q
      induction q with
      | nil => intro ha hCa; exact ⟨ha, hCa⟩
      | @cons a b' b hadj _ ih =>
        intro ha hCa
        have hb'S : b'.1 ∈ ((S : Set α)ᶜ) := fun hb'inS =>
          b'.2 (Finset.mem_filter.mpr ⟨hb'inS, ⟨⟨a.1, ha⟩, hCa, hadj.symm⟩⟩)
        have hCb' : H.connectedComponentMk ⟨b'.1, hb'S⟩ = C := by
          rw [← hCa]
          exact (SimpleGraph.ConnectedComponent.eq.mpr
            (show H.Adj ⟨a.1, ha⟩ ⟨b'.1, hb'S⟩ from hadj).reachable).symm
        exact ih hb'S hCb'
    obtain ⟨hv'S, hCv'⟩ := hstay p v.2 hv
    have heq : (⟨v'.1, hv'S⟩ : ↥((S : Set α)ᶜ)) = v' := Subtype.ext rfl
    have hv'C : H.connectedComponentMk v' = C' := hv'
    rw [heq, hv'C] at hCv'
    exact hC'ne hCv'
  exact vertexConnectivity_le_of_not_connected_compl hnc

/-- **General `m = 1` Toughness Bound (`allKappa_m1_toughness_general`)**:
For **every** `k = vertexConnectivity G ≥ 2` and **every arbitrary** vertex cut `S : Finset α`
with `2 ≤ c(G - S)`, an `m = 1` WOWII #199 graph satisfies
`κ(G) * c(G - S) ≤ (κ(G) / 2 + 1) * S.card` (exact-sharp!). -/
theorem allKappa_m1_toughness_general [Nontrivial α]
    (G : SimpleGraph α)
    (hk2 : 2 ≤ vertexConnectivity G)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    {I : Finset α} (hm1 : IsM1MIS G I)
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (S : Finset α)
    (hu2 : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    vertexConnectivity G * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤
      (vertexConnectivity G / 2 + 1) * S.card := by
  classical
  set k := vertexConnectivity G
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  let H := G.induce ((S : Set α)ᶜ)
  let Comp := H.ConnectedComponent
  have hfin : Finite Comp := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype Comp := Fintype.ofFinite Comp
  have hcardC : Fintype.card Comp = Nat.card Comp := (Nat.card_eq_fintype_card (α := Comp)).symm
  obtain ⟨hI1, hNI, _⟩ := m1_compNbhd_bounds hm1 hImax htree S
  have hsum_eq : ∑ C : Comp, (S.filter (fun x => adjComp G S x C)).card =
      ∑ x ∈ S, (compNbhd G S x).card := by
    calc ∑ C : Comp, (S.filter (fun x => adjComp G S x C)).card
        = ∑ C : Comp, ∑ x ∈ S, (if adjComp G S x C then 1 else 0) :=
          Finset.sum_congr rfl (fun C _ => Finset.card_filter _ S)
      _ = ∑ x ∈ S, ∑ C : Comp, (if adjComp G S x C then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ S, (compNbhd G S x).card :=
          Finset.sum_congr rfl (fun x _ => by
            rw [← Finset.card_filter]
            exact congrArg Finset.card (Finset.ext fun C => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact mem_compNbhd.symm))
  calc k * Nat.card Comp
      = ∑ _C : Comp, k := by rw [Finset.sum_const, Finset.card_univ, hcardC, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ C : Comp, (S.filter (fun x => adjComp G S x C)).card :=
        Finset.sum_le_sum (fun C _ => m1_comp_nb_ge_kappa hu2 C)
    _ = ∑ x ∈ S, (compNbhd G S x).card := hsum_eq
    _ ≤ ∑ _x ∈ S, (k / 2 + 1) := Finset.sum_le_sum (fun x hx => by
        by_cases hxI : x ∈ I
        · have := hI1 x hx hxI; omega
        · exact hNI x hx hxI)
    _ = (k / 2 + 1) * S.card := by simp [Nat.mul_comm]

/-- **All-`κ` `m = 1` Fiber-Closed 2-Toughness (`allKappa_m1_two_tough`)**:
For **every** `k = vertexConnectivity G ≥ 2` and **every fiber-closed separator** `S : Finset α`
(`∀ a ∈ I, (S ∩ m1Fiber G I a).Nonempty → insert a (m1Fiber G I a) ⊆ S`, which includes every
quotient separator `S_Q ∪ S_V`), we have:
`κ(G) * c(G - S) ≤ (κ(G) / 2) * S.card` and hence **`2 * c(G - S) ≤ S.card`**! -/
theorem allKappa_m1_two_tough [Nontrivial α]
    (G : SimpleGraph α)
    (hk2 : 2 ≤ vertexConnectivity G)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    {I : Finset α} (hm1 : IsM1MIS G I)
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (S : Finset α)
    (hclosed : ∀ a ∈ I, (S ∩ m1Fiber G I a).Nonempty → insert a (m1Fiber G I a) ⊆ S)
    (hu2 : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    vertexConnectivity G * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤
      (vertexConnectivity G / 2) * S.card ∧
    2 * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card := by
  classical
  set k := vertexConnectivity G
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  let H := G.induce ((S : Set α)ᶜ)
  let Comp := H.ConnectedComponent
  have hfin : Finite Comp := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype Comp := Fintype.ofFinite Comp
  have hcardC : Fintype.card Comp = Nat.card Comp := (Nat.card_eq_fintype_card (α := Comp)).symm
  obtain ⟨hI1, _, hclBound⟩ := m1_compNbhd_bounds hm1 hImax htree S
  have hsum_eq : ∑ C : Comp, (S.filter (fun x => adjComp G S x C)).card =
      ∑ x ∈ S, (compNbhd G S x).card := by
    calc ∑ C : Comp, (S.filter (fun x => adjComp G S x C)).card
        = ∑ C : Comp, ∑ x ∈ S, (if adjComp G S x C then 1 else 0) :=
          Finset.sum_congr rfl (fun C _ => Finset.card_filter _ S)
      _ = ∑ x ∈ S, ∑ C : Comp, (if adjComp G S x C then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ S, (compNbhd G S x).card :=
          Finset.sum_congr rfl (fun x _ => by
            rw [← Finset.card_filter]
            exact congrArg Finset.card (Finset.ext fun C => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact mem_compNbhd.symm))
  have hk_bound : k * Nat.card Comp ≤ (k / 2) * S.card := by
    calc k * Nat.card Comp
        = ∑ _C : Comp, k := by rw [Finset.sum_const, Finset.card_univ, hcardC, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ C : Comp, (S.filter (fun x => adjComp G S x C)).card :=
          Finset.sum_le_sum (fun C _ => m1_comp_nb_ge_kappa hu2 C)
      _ = ∑ x ∈ S, (compNbhd G S x).card := hsum_eq
      _ ≤ ∑ _x ∈ S, (k / 2) := Finset.sum_le_sum (fun x hx => by
          by_cases hxI : x ∈ I
          · have := hI1 x hx hxI; omega
          · obtain ⟨a, ⟨haI, hxF⟩, _⟩ := m1_unique_fiber hm1 hxI
            exact hclBound x hx a haI hxF (hclosed a haI ⟨x, Finset.mem_inter.mpr ⟨hx, hxF⟩⟩))
      _ = (k / 2) * S.card := by simp [Nat.mul_comm]
  have h2_bound : 2 * Nat.card Comp ≤ S.card := by
    have hmul : k * (2 * Nat.card Comp) ≤ k * S.card := by
      calc k * (2 * Nat.card Comp) = 2 * (k * Nat.card Comp) := by ring
        _ ≤ 2 * ((k / 2) * S.card) := Nat.mul_le_mul_left 2 hk_bound
        _ = (2 * (k / 2)) * S.card := by ring
        _ ≤ k * S.card := Nat.mul_le_mul_right S.card (by omega)
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  exact ⟨hk_bound, h2_bound⟩

/-- **König's Matching Theorem via Defect-Hall**:
If every vertex cover `T ⊆ L ∪ R` of a bipartite relation `E` between `L` and `R` has `k ≤ T.card`,
then there is a matching of size `k`: a subset `A ⊆ L` of size `k` and an injection `m` on `A` into
`R` with `∀ x ∈ A, E x (m x)`. -/
private lemma bipartite_matching_of_vertexCover_ge
    (L R : Finset α) (E : α → α → Prop) (k : ℕ)
    (hvc : ∀ T : Finset α, T ⊆ L ∪ R →
      (∀ a ∈ L, ∀ b ∈ R, E a b → a ∈ T ∨ b ∈ T) → k ≤ T.card) :
    ∃ A : Finset α, A ⊆ L ∧ A.card = k ∧
      ∃ m : α → α, Set.InjOn m (A : Set α) ∧ ∀ x ∈ A, m x ∈ R ∧ E x (m x) := by
  classical
  have hkL : k ≤ L.card := hvc L Finset.subset_union_left (fun _ ha _ _ _ => Or.inl ha)
  set d := L.card - k
  let F : ↥L → Finset (α ⊕ Fin d) := fun x =>
    (R.filter (E x.1)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩
  have hHall : ∀ s : Finset ↥L, s.card ≤ (s.biUnion F).card := by
    intro s
    by_cases hs : s = ∅
    · simp [hs]
    obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    let X : Finset α := s.image Subtype.val
    have hXL : X ⊆ L := fun a ha => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact x.2
    have hXcard : X.card = s.card :=
      Finset.card_image_of_injective s Subtype.val_injective
    let NR : Finset α := R.filter (fun b => ∃ a ∈ X, E a b)
    let T : Finset α := (L \ X) ∪ NR
    have hTsub : T ⊆ L ∪ R := Finset.union_subset
      (Finset.Subset.trans Finset.sdiff_subset Finset.subset_union_left)
      (Finset.Subset.trans (Finset.filter_subset _ R) Finset.subset_union_right)
    have hTcov : ∀ a ∈ L, ∀ b ∈ R, E a b → a ∈ T ∨ b ∈ T := by
      intro a haL b hbR hab
      by_cases haX : a ∈ X
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbR, a, haX, hab⟩))
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haL, haX⟩))
    have hkT : k ≤ T.card := hvc T hTsub hTcov
    have hTle : T.card ≤ (L.card - s.card) + NR.card := by
      calc T.card ≤ (L \ X).card + NR.card := Finset.card_union_le _ _
        _ = (L.card - X.card) + NR.card := by rw [Finset.card_sdiff_of_subset hXL]
        _ = (L.card - s.card) + NR.card := by rw [hXcard]
    have hbi_eq : s.biUnion F =
        NR.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext z
      simp only [Finset.mem_biUnion, F, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ, true_and, NR, X,
        Finset.mem_image]
      constructor
      · rintro ⟨x, hx, ⟨b, ⟨hbR, hxb⟩, rfl⟩ | ⟨j, rfl⟩⟩
        · exact Or.inl ⟨b, ⟨hbR, x.1, ⟨x, hx, rfl⟩, hxb⟩, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rintro (⟨b, ⟨hbR, _, ⟨x, hx, rfl⟩, hxb⟩, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨x, hx, Or.inl ⟨b, ⟨hbR, hxb⟩, rfl⟩⟩
        · exact ⟨x₀, hx₀, Or.inr ⟨j, rfl⟩⟩
    have hdisj_lr : Disjoint (NR.map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
      cases h
    rw [hbi_eq, Finset.card_union_of_disjoint hdisj_lr, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    have hs_leL : s.card ≤ L.card := by rw [← hXcard]; exact Finset.card_le_card hXL
    omega
  obtain ⟨φ, hφ_inj, hφ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' F).mp hHall
  let goodS : Finset ↥L := Finset.univ.filter (fun x => (φ x).isLeft)
  let badS : Finset ↥L := Finset.univ.filter (fun x => !(φ x).isLeft)
  have hbad_le : badS.card ≤ d := by
    have hsub : badS.image φ ⊆ (Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hnotL : !(φ x).isLeft := (Finset.mem_filter.mp hx).2
      cases hφx : φ x with
      | inl _ => simp [hφx] at hnotL
      | inr j => exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    calc badS.card = (badS.image φ).card := (Finset.card_image_of_injective badS hφ_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩).card :=
          Finset.card_le_card hsub
      _ = d := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hadd : goodS.card + badS.card = L.card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ↥L))
      (fun x => (φ x).isLeft = true)
    simpa [goodS, badS, Fintype.card_coe] using this
  have hgood_ge : k ≤ goodS.card := by omega
  obtain ⟨subS, hsubS, hsubS_card⟩ := Finset.exists_subset_card_eq hgood_ge
  let A : Finset α := subS.image Subtype.val
  have hAL : A ⊆ L := fun a ha => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact x.2
  have hAcard : A.card = k := by
    rw [Finset.card_image_of_injective subS Subtype.val_injective, hsubS_card]
  let m : α → α := fun a =>
    if ha : a ∈ L then
      match φ ⟨a, ha⟩ with
      | Sum.inl b => b
      | Sum.inr _ => a
    else a
  have hm_spec : ∀ x ∈ A, ∃ hxL : x ∈ L, φ ⟨x, hxL⟩ = Sum.inl (m x) ∧ m x ∈ R ∧ E x (m x) := by
    intro x hxA
    obtain ⟨u, huSub, rfl⟩ := Finset.mem_image.mp hxA
    have huL : u.1 ∈ L := u.2
    have hmem := hφ_mem u
    have hisL : (φ u).isLeft = true := (Finset.mem_filter.mp (hsubS huSub)).2
    cases hφu : φ u with
    | inr _ => simp [hφu] at hisL
    | inl b =>
      have hmb : m u.1 = b := by simp [m, huL, hφu]
      have hb_in : Sum.inl b ∈ F u := hφu ▸ hmem
      simp only [F, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        Finset.mem_filter, Finset.mem_univ, true_and] at hb_in
      rcases hb_in with ⟨b', ⟨hb'R, hub'⟩, heq⟩ | ⟨_, h⟩
      · cases heq
        exact ⟨huL, by rw [hmb]; exact hφu, hmb ▸ hb'R, hmb ▸ hub'⟩
      · cases h
  refine ⟨A, hAL, hAcard, m, ?_, fun x hx => ⟨(hm_spec x hx).2.2.1, (hm_spec x hx).2.2.2⟩⟩
  intro x hx y hy hxy
  obtain ⟨hxL, hφx, _, _⟩ := hm_spec x hx
  obtain ⟨hyL, hφy, _, _⟩ := hm_spec y hy
  have h1 : φ ⟨x, hxL⟩ = φ ⟨y, hyL⟩ := by rw [hφx, hφy, hxy]
  exact congrArg Subtype.val (hφ_inj h1)

/-- **All-`κ` `m = 1` Simultaneous Vertex-Disjoint 2-Matchings (`allKappa_m1_simultaneous_two_matching`)**:
For **every** `k = vertexConnectivity G ≥ 2` and **every** separator `S_Q` of `m1QuotientGraph G I`
separating `Q - S_Q` into `r ≥ 2` components `CompQ`, letting `S_V := S_Q.biUnion (m1Fiber G I)`,
there exist **globally injective** maps `u, w : CompQ × Fin 2 → α` such that for every
`C : CompQ` and `i : Fin 2`:
- `u (C, i) ∈ S_V`,
- `w (C, i) ∈ m1QuotCompUnion G I S_Q C`, and
- `G.Adj (u (C, i)) (w (C, i))`! -/
theorem allKappa_m1_simultaneous_two_matching [Nontrivial α]
    (G : SimpleGraph α)
    (hk2 : 2 ≤ vertexConnectivity G)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    {I : Finset α} (hm1 : IsM1MIS G I)
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (S_Q : Finset {a : α // a ∈ I})
    (hu2 : 2 ≤ Nat.card ((m1QuotientGraph G I).induce ((S_Q : Set {a : α // a ∈ I})ᶜ)).ConnectedComponent) :
    let Q := m1QuotientGraph G I
    let CompQ := (Q.induce ((S_Q : Set {a : α // a ∈ I})ᶜ)).ConnectedComponent
    let S_V : Finset α := S_Q.biUnion (fun a => m1Fiber G I a.1)
    ∃ u w : CompQ × Fin 2 → α,
      Function.Injective u ∧
      Function.Injective w ∧
      ∀ (C : CompQ) (i : Fin 2),
        u (C, i) ∈ S_V ∧
        w (C, i) ∈ m1QuotCompUnion G I S_Q C ∧
        G.Adj (u (C, i)) (w (C, i)) := by
  classical
  set k := vertexConnectivity G
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  let Q := m1QuotientGraph G I
  let HQ := Q.induce ((S_Q : Set {a : α // a ∈ I})ᶜ)
  let CompQ := HQ.ConnectedComponent
  have hfinQ : Finite CompQ := Finite.of_surjective HQ.connectedComponentMk Quot.exists_rep
  let _ : Fintype CompQ := Fintype.ofFinite CompQ
  have hcardQ : Fintype.card CompQ = Nat.card CompQ := (Nat.card_eq_fintype_card (α := CompQ)).symm
  let S_V : Finset α := S_Q.biUnion (fun a => m1Fiber G I a.1)
  let V_C (C : CompQ) : Finset α :=
    (Finset.univ.filter (fun b : {a : α // a ∈ I} =>
      ∃ hb : b ∉ S_Q, HQ.connectedComponentMk ⟨b, hb⟩ = C)).biUnion (fun b => m1Fiber G I b.1)
  have hVC_sub : ∀ C : CompQ, V_C C ⊆ m1QuotCompUnion G I S_Q C := by
    intro C v hv
    obtain ⟨b, hb, hvF⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_insert_of_mem hvF⟩
  have hVC_disj : ∀ C₁ C₂ : CompQ, C₁ ≠ C₂ → Disjoint (V_C C₁) (V_C C₂) := by
    intro C₁ C₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨b₁, hb₁, hvF₁⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨b₂, hb₂, hvF₂⟩ := Finset.mem_biUnion.mp hv2
    have hb_eq : b₁ = b₂ := Subtype.ext ((m1_unique_fiber hm1 (mem_m1Fiber.mp hvF₁).1).unique
      ⟨b₁.2, hvF₁⟩ ⟨b₂.2, hvF₂⟩)
    obtain ⟨hb₁NS, hmk1⟩ := (Finset.mem_filter.mp hb₁).2
    obtain ⟨hb₂NS, hmk2⟩ := (Finset.mem_filter.mp hb₂).2
    subst hb_eq
    exact hne (hmk1.symm.trans hmk2)
  have hSV_disj_I : Disjoint S_V I := by
    rw [Finset.disjoint_left]; intro v hv
    obtain ⟨_, _, hvF⟩ := Finset.mem_biUnion.mp hv; exact (mem_m1Fiber.mp hvF).1
  have hVC_disj_I : ∀ C : CompQ, Disjoint (V_C C) I := by
    intro C; rw [Finset.disjoint_left]; intro v hv
    obtain ⟨_, _, hvF⟩ := Finset.mem_biUnion.mp hv; exact (mem_m1Fiber.mp hvF).1
  -- Step 1: By König (`bipartite_matching_of_vertexCover_ge`), each `C : CompQ` has a `k`-matching `(A C, m C)` between `S_V` and `V_C C`.
  have hmatch_C : ∀ C : CompQ, ∃ A : Finset α, A ⊆ S_V ∧ A.card = k ∧
      ∃ m : α → α, Set.InjOn m (A : Set α) ∧ ∀ x ∈ A, m x ∈ V_C C ∧ G.Adj x (m x) := by
    intro C
    refine bipartite_matching_of_vertexCover_ge S_V (V_C C) G.Adj k ?_
    intro T hTsub hTcov
    have hu2' : 2 ≤ Nat.card CompQ := hu2
    have : Nontrivial CompQ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨C', hC'ne⟩ := exists_ne C
    obtain ⟨b, hbC⟩ := Quot.exists_rep C
    obtain ⟨b', hb'C'⟩ := Quot.exists_rep C'
    have hT_disj_I : Disjoint T I :=
      Disjoint.mono_left hTsub (Finset.disjoint_union_left.mpr ⟨hSV_disj_I, hVC_disj_I C⟩)
    have hbNT : b.1.1 ∈ ((T : Set α)ᶜ) := fun h => Finset.disjoint_left.mp hT_disj_I h b.1.2
    have hb'NT : b'.1.1 ∈ ((T : Set α)ᶜ) := fun h => Finset.disjoint_left.mp hT_disj_I h b'.1.2
    have hnc : ¬ (G.induce ((T : Set α)ᶜ)).Connected := by
      intro hconn
      obtain ⟨p⟩ := hconn ⟨b.1.1, hbNT⟩ ⟨b'.1.1, hb'NT⟩
      have hstay : ∀ {x y : ↥((T : Set α)ᶜ)}, (G.induce ((T : Set α)ᶜ)).Walk x y →
          x.1 ∈ m1QuotCompUnion G I S_Q C → y.1 ∈ m1QuotCompUnion G I S_Q C := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons x z y hxz _ ih =>
          intro hxU
          apply ih
          obtain ⟨bx, hbx, hx_in⟩ := Finset.mem_biUnion.mp hxU
          obtain ⟨hbxNS, hmkx⟩ := (Finset.mem_filter.mp hbx).2
          rcases Finset.mem_insert.mp hx_in with hxb | hxF
          · -- `x.1 = bx.1 ∈ I`: any neighbor `z.1` lies in `m1Fiber G I bx.1 ⊆ m1QuotCompUnion`!
            have hGxz : G.Adj x.1 z.1 := hxz
            have hbxz : G.Adj bx.1 z.1 := hxb ▸ hGxz
            have hzNI : z.1 ∉ I := fun hzI => hm1.1 bx.2 hzI (G.ne_of_adj hbxz) hbxz
            exact Finset.mem_biUnion.mpr ⟨bx, hbx,
              Finset.mem_insert_of_mem (mem_m1Fiber.mpr ⟨hzNI, hbxz.symm⟩)⟩
          · -- `x.1 ∈ m1Fiber G I bx.1 ⊆ V_C C`.
            by_cases hzI : z.1 ∈ I
            · have hzb : z.1 = bx.1 := (m1_unique_fiber hm1 (mem_m1Fiber.mp hxF).1).unique
                ⟨hzI, mem_m1Fiber.mpr ⟨(mem_m1Fiber.mp hxF).1, hxz⟩⟩ ⟨bx.2, hxF⟩
              exact Finset.mem_biUnion.mpr ⟨bx, hbx, hzb.symm ▸ Finset.mem_insert_self bx.1 _⟩
            · obtain ⟨bz, ⟨hbzI, hzF⟩, _⟩ := m1_unique_fiber hm1 hzI
              let bz' : {a : α // a ∈ I} := ⟨bz, hbzI⟩
              by_cases hbzSQ : bz' ∈ S_Q
              · exfalso
                have hzSV : z.1 ∈ S_V := Finset.mem_biUnion.mpr ⟨bz', hbzSQ, hzF⟩
                have hxVC : x.1 ∈ V_C C := Finset.mem_biUnion.mpr ⟨bx, hbx, hxF⟩
                rcases hTcov z.1 hzSV x.1 hxVC hxz.symm with hzT | hxT
                · exact z.2 hzT
                · exact x.2 hxT
              · have hmkz : HQ.connectedComponentMk ⟨bz', hbzSQ⟩ = C := by
                  rw [← hmkx]
                  by_cases heq : bx = bz'
                  · subst heq; rfl
                  · have hQadj : HQ.Adj ⟨bx, hbxNS⟩ ⟨bz', hbzSQ⟩ := ⟨heq, x.1, hxF, z.1, hzF, hxz⟩
                    exact (SimpleGraph.ConnectedComponent.eq.mpr hQadj.reachable).symm
                exact Finset.mem_biUnion.mpr ⟨bz',
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbzSQ, hmkz⟩,
                  Finset.mem_insert_of_mem hzF⟩
      have hb_in : b.1.1 ∈ m1QuotCompUnion G I S_Q C :=
        Finset.mem_biUnion.mpr ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2, hbC⟩,
          Finset.mem_insert_self b.1.1 _⟩
      have hb'_in := hstay p hb_in
      obtain ⟨b'', hb'', hb'_mem⟩ := Finset.mem_biUnion.mp hb'_in
      obtain ⟨hb''NS, hmk''⟩ := (Finset.mem_filter.mp hb'').2
      rcases Finset.mem_insert.mp hb'_mem with heq | hF
      · have hbeq : b'.1 = b'' := Subtype.ext heq
        have hsub_eq : b' = ⟨b'', hb''NS⟩ := Subtype.ext hbeq
        exact hC'ne (hb'C'.symm.trans (hsub_eq ▸ hmk''))
      · exact (mem_m1Fiber.mp hF).1 b'.1.2
    exact vertexConnectivity_le_of_not_connected_compl hnc
  let A (C : CompQ) : Finset α := (hmatch_C C).choose
  let m (C : CompQ) : α → α := (hmatch_C C).choose_spec.2.2.choose
  have hA_sub : ∀ C : CompQ, A C ⊆ S_V := fun C => (hmatch_C C).choose_spec.1
  have hA_card : ∀ C : CompQ, (A C).card = k := fun C => (hmatch_C C).choose_spec.2.1
  have hm_inj : ∀ C : CompQ, Set.InjOn (m C) (A C : Set α) := fun C =>
    (hmatch_C C).choose_spec.2.2.choose_spec.1
  have hm_spec : ∀ C : CompQ, ∀ x ∈ A C, m C x ∈ V_C C ∧ G.Adj x (m C x) := fun C =>
    (hmatch_C C).choose_spec.2.2.choose_spec.2
  -- Step 2: Every `x ∈ S_V` lies in `A C` for at most `k / 2` components `C : CompQ`.
  let S_closed : Finset α := S_Q.image Subtype.val ∪ S_V
  let H_cl := G.induce ((S_closed : Set α)ᶜ)
  have hS_closed_sub : ∀ a ∈ S_Q, insert a.1 (m1Fiber G I a.1) ⊆ S_closed := by
    intro a ha v hv
    rcases Finset.mem_insert.mp hv with rfl | hvF
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, hvF⟩)
  have hx_deg_le : ∀ x ∈ S_V, (Finset.univ.filter (fun C : CompQ => x ∈ A C)).card ≤ k / 2 := by
    intro x hxSV
    obtain ⟨a, haSQ, hxF⟩ := Finset.mem_biUnion.mp hxSV
    have hbound := (m1_compNbhd_bounds hm1 hImax htree S_closed).2.2 x
      (Finset.mem_union_right _ hxSV) a.1 a.2 hxF (hS_closed_sub a haSQ)
    -- Map each `C` with `x ∈ A C` to the `G - S_closed` component of `m C x`!
    have hVC_disj_Scl : ∀ C : CompQ, ∀ v ∈ V_C C, v ∉ S_closed := by
      intro C v hv hvS
      obtain ⟨b, hb, hvF⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hbNS, _⟩ := (Finset.mem_filter.mp hb).2
      rcases Finset.mem_union.mp hvS with hvI | hvSV
      · obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hvI
        exact (mem_m1Fiber.mp hvF).1 a'.2
      · obtain ⟨a', ha'SQ, hvFa'⟩ := Finset.mem_biUnion.mp hvSV
        have hba : b = a' := Subtype.ext ((m1_unique_fiber hm1 (mem_m1Fiber.mp hvF).1).unique
          ⟨b.2, hvF⟩ ⟨a'.2, hvFa'⟩)
        exact hbNS (hba ▸ ha'SQ)
    let toComp (C : CompQ) : H_cl.ConnectedComponent :=
      if h : x ∈ A C then
        H_cl.connectedComponentMk ⟨m C x, hVC_disj_Scl C (m C x) (hm_spec C x h).1⟩
      else
        H_cl.connectedComponentMk ⟨(Quot.exists_rep C).choose.1.1, by
          intro hmem
          rcases Finset.mem_union.mp hmem with hI | hSV
          · obtain ⟨a', ha'SQ, heq⟩ := Finset.mem_image.mp hI
            exact (Quot.exists_rep C).choose.2 (Subtype.ext heq.symm ▸ ha'SQ)
          · exact Finset.disjoint_left.mp hSV_disj_I hSV (Quot.exists_rep C).choose.1.2⟩
    have h_stay_cl : ∀ {C : CompQ} {u v : ↥((S_closed : Set α)ᶜ)}, H_cl.Walk u v →
        u.1 ∈ m1QuotCompUnion G I S_Q C → v.1 ∈ m1QuotCompUnion G I S_Q C := by
      intro C u v q
      induction q with
      | nil => exact id
      | @cons u z v huz _ ih =>
        intro huU
        apply ih
        obtain ⟨bu, hbu, hu_in⟩ := Finset.mem_biUnion.mp huU
        obtain ⟨hbuNS, hmku⟩ := (Finset.mem_filter.mp hbu).2
        rcases Finset.mem_insert.mp hu_in with hub | huF
        · have hGuz : G.Adj u.1 z.1 := huz
          have hbuz : G.Adj bu.1 z.1 := hub ▸ hGuz
          have hzNI : z.1 ∉ I := fun hzI => hm1.1 bu.2 hzI (G.ne_of_adj hbuz) hbuz
          exact Finset.mem_biUnion.mpr ⟨bu, hbu,
            Finset.mem_insert_of_mem (mem_m1Fiber.mpr ⟨hzNI, hbuz.symm⟩)⟩
        · by_cases hzI : z.1 ∈ I
          · have hzb : z.1 = bu.1 := (m1_unique_fiber hm1 (mem_m1Fiber.mp huF).1).unique
              ⟨hzI, mem_m1Fiber.mpr ⟨(mem_m1Fiber.mp huF).1, huz⟩⟩ ⟨bu.2, huF⟩
            exact Finset.mem_biUnion.mpr ⟨bu, hbu, hzb.symm ▸ Finset.mem_insert_self bu.1 _⟩
          · obtain ⟨bz, ⟨hbzI, hzF⟩, _⟩ := m1_unique_fiber hm1 hzI
            let bz' : {a : α // a ∈ I} := ⟨bz, hbzI⟩
            have hbzNS : bz' ∉ S_Q := fun hbzSQ =>
              z.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨bz', hbzSQ, hzF⟩))
            have hmkz : HQ.connectedComponentMk ⟨bz', hbzNS⟩ = C := by
              rw [← hmku]
              by_cases heq : bu = bz'
              · subst heq; rfl
              · have hQadj : HQ.Adj ⟨bu, hbuNS⟩ ⟨bz', hbzNS⟩ := ⟨heq, u.1, huF, z.1, hzF, huz⟩
                exact (SimpleGraph.ConnectedComponent.eq.mpr hQadj.reachable).symm
            exact Finset.mem_biUnion.mpr ⟨bz',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbzNS, hmkz⟩,
              Finset.mem_insert_of_mem hzF⟩
    calc (Finset.univ.filter (fun C : CompQ => x ∈ A C)).card
        ≤ (compNbhd G S_closed x).card := by
          refine Finset.card_le_card_of_injOn toComp ?_ ?_
          · intro C hC
            have hxAC : x ∈ A C := (Finset.mem_filter.mp hC).2
            simp only [toComp, hxAC, ↓reduceDIte]
            exact mem_compNbhd.mpr ⟨⟨m C x, hVC_disj_Scl C _ (hm_spec C x hxAC).1⟩, rfl,
              (hm_spec C x hxAC).2⟩
          · intro C₁ hC₁ C₂ hC₂ heq
            have hx1 : x ∈ A C₁ := (Finset.mem_filter.mp hC₁).2
            have hx2 : x ∈ A C₂ := (Finset.mem_filter.mp hC₂).2
            simp only [toComp, hx1, hx2, ↓reduceDIte] at heq
            obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
            have hmem1 : m C₂ x ∈ m1QuotCompUnion G I S_Q C₁ :=
              h_stay_cl p (hVC_sub C₁ (hm_spec C₁ x hx1).1)
            obtain ⟨b₁, hb₁, hm_in1⟩ := Finset.mem_biUnion.mp hmem1
            obtain ⟨b₂, hb₂, hm_in2⟩ := Finset.mem_biUnion.mp (hm_spec C₂ x hx2).1
            rcases Finset.mem_insert.mp hm_in1 with heqb | hmF1
            · exact ((mem_m1Fiber.mp hm_in2).1 (heqb ▸ b₁.2)).elim
            · have hb_eq : b₁ = b₂ := Subtype.ext ((m1_unique_fiber hm1 (mem_m1Fiber.mp hmF1).1).unique
                ⟨b₁.2, hmF1⟩ ⟨b₂.2, hm_in2⟩)
              obtain ⟨_, hmk1⟩ := (Finset.mem_filter.mp hb₁).2
              obtain ⟨_, hmk2⟩ := (Finset.mem_filter.mp hb₂).2
              subst hb_eq
              exact hmk1.symm.trans hmk2
      _ ≤ k / 2 := hbound
  -- Step 3: Apply 2-Hall on `t : CompQ × Fin 2 → Finset α := fun p => A p.1`!
  let t : CompQ × Fin 2 → Finset α := fun p => A p.1
  have hHall : ∀ s : Finset (CompQ × Fin 2), s.card ≤ (s.biUnion t).card := by
    intro s
    let J : Finset CompQ := s.image Prod.fst
    have hs_le : s.card ≤ 2 * J.card := by
      have hsub : s ⊆ J ×ˢ (Finset.univ : Finset (Fin 2)) := by
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ _⟩
      calc s.card ≤ (J ×ˢ (Finset.univ : Finset (Fin 2))).card := Finset.card_le_card hsub
        _ = 2 * J.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    have hbi_eq : s.biUnion t = J.biUnion A := by
      ext x
      simp only [Finset.mem_biUnion, t, J, Finset.mem_image]
      constructor
      · rintro ⟨p, hp, hxp⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, hxp⟩
      · rintro ⟨C, ⟨p, hp, rfl⟩, hxp⟩; exact ⟨p, hp, hxp⟩
    rw [hbi_eq]
    have hdbl : k * J.card ≤ (k / 2) * (J.biUnion A).card := by
      calc k * J.card
          = ∑ C ∈ J, (A C).card := by
            rw [Finset.sum_congr rfl (fun C _ => hA_card C), Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ = ∑ C ∈ J, ∑ x ∈ J.biUnion A, (if x ∈ A C then 1 else 0) :=
            Finset.sum_congr rfl (fun C hC => by
              rw [← Finset.card_filter]
              exact congrArg Finset.card (Finset.ext fun x => by
                simp only [Finset.mem_filter, Finset.mem_biUnion]
                exact ⟨fun hx => ⟨⟨C, hC, hx⟩, hx⟩, fun h => h.2⟩))
        _ = ∑ x ∈ J.biUnion A, ∑ C ∈ J, (if x ∈ A C then 1 else 0) := Finset.sum_comm
        _ ≤ ∑ _x ∈ J.biUnion A, (k / 2) := Finset.sum_le_sum (fun x hx => by
            obtain ⟨C₀, _, hxC₀⟩ := Finset.mem_biUnion.mp hx
            have hxSV : x ∈ S_V := hA_sub C₀ hxC₀
            calc ∑ C ∈ J, (if x ∈ A C then 1 else 0)
                = (J.filter (fun C => x ∈ A C)).card := (Finset.card_filter _ J).symm
              _ ≤ (Finset.univ.filter (fun C : CompQ => x ∈ A C)).card :=
                  Finset.card_le_card (fun C hC => Finset.mem_filter.mpr
                    ⟨Finset.mem_univ C, (Finset.mem_filter.mp hC).2⟩)
              _ ≤ k / 2 := hx_deg_le x hxSV)
        _ = (k / 2) * (J.biUnion A).card := by simp [Nat.mul_comm]
    have h2J : 2 * J.card ≤ (J.biUnion A).card := by
      have hmul : k * (2 * J.card) ≤ k * (J.biUnion A).card := by
        calc k * (2 * J.card) = 2 * (k * J.card) := by ring
          _ ≤ 2 * ((k / 2) * (J.biUnion A).card) := Nat.mul_le_mul_left 2 hdbl
          _ = (2 * (k / 2)) * (J.biUnion A).card := by ring
          _ ≤ k * (J.biUnion A).card := Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    omega
  obtain ⟨u, hu_inj, hu_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  let w : CompQ × Fin 2 → α := fun p => m p.1 (u p)
  have hw_inj : Function.Injective w := by
    intro p₁ p₂ heq
    by_cases hC : p₁.1 = p₂.1
    · have hu1 : u p₁ ∈ A p₁.1 := hu_mem p₁
      have hu2 : u p₂ ∈ A p₁.1 := hC ▸ hu_mem p₂
      have heq' : m p₁.1 (u p₁) = m p₁.1 (u p₂) := by simpa [w, hC] using heq
      exact hu_inj (hm_inj p₁.1 hu1 hu2 heq')
    · exfalso
      have hw1 : w p₁ ∈ V_C p₁.1 := (hm_spec p₁.1 (u p₁) (hu_mem p₁)).1
      have hw2 : w p₂ ∈ V_C p₂.1 := (hm_spec p₂.1 (u p₂) (hu_mem p₂)).1
      exact Finset.disjoint_left.mp (hVC_disj p₁.1 p₂.1 hC) hw1 (heq ▸ hw2)
  exact ⟨u, w, hu_inj, hw_inj, fun C i =>
    ⟨hA_sub C (hu_mem (C, i)), hVC_sub C (hm_spec C (u (C, i)) (hu_mem (C, i))).1,
      (hm_spec C (u (C, i)) (hu_mem (C, i))).2⟩⟩

end M1CoronaAndQuotient

/-! ### Part 3: Exact `sc(G) ≤ 1` `gap ≥ +2` (`tree ≥ κ + 4`) Barrier Theorems -/

section SeparatorGapBarriers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The path-cover number `π(H)` of a finite graph `H`: the minimum number of vertex-disjoint
nonempty simple paths covering all vertices of `H`. -/
noncomputable def pathCoverNumber {β : Type*} [Fintype β] (H : SimpleGraph β) : ℕ :=
  open scoped Classical in
  sInf {n : ℕ | ∃ P : List (List β), IsPathCover H P ∧ P.length = n}

private lemma exists_trivial_pathCover {β : Type*} [Fintype β] (H : SimpleGraph β) :
    ∃ P : List (List β), IsPathCover H P ∧ P.length = Fintype.card β := by
  let L := (Finset.univ : Finset β).toList
  let P := L.map (fun v => [v])
  have hflat : P.flatten = L := by
    have haux : ∀ xs : List β, (xs.map (fun v => [v])).flatten = xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons a t ih => simp [ih]
    exact haux L
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨List.cons_ne_nil v [], List.isChain_singleton v⟩
  · rw [hflat]; exact Finset.nodup_toList _
  · intro v; rw [hflat]; exact Finset.mem_toList.mpr (Finset.mem_univ v)
  · simp [P, L]

private lemma pathCoverNumber_spec {β : Type*} [Fintype β] (H : SimpleGraph β) :
    (∃ P : List (List β), IsPathCover H P ∧ P.length = pathCoverNumber H) ∧
    (∀ Q : List (List β), IsPathCover H Q → pathCoverNumber H ≤ Q.length) := by
  classical
  have hne : {n : ℕ | ∃ P : List (List β), IsPathCover H P ∧ P.length = n}.Nonempty :=
    ⟨Fintype.card β, exists_trivial_pathCover H⟩
  exact ⟨Nat.sInf_mem hne, fun Q hQ => Nat.sInf_le ⟨Q, hQ, rfl⟩⟩

private lemma one_le_pathCoverNumber {β : Type*} [Fintype β] [Nonempty β] (H : SimpleGraph β) :
    1 ≤ pathCoverNumber H := by
  obtain ⟨P, hP, hPlen⟩ := (pathCoverNumber_spec H).1
  by_contra h0
  have hnil : P = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty β)
  have := hP.2.2 v₀
  simp [hnil] at this

private lemma sb_isChain_append {β : Type*} {G : SimpleGraph β} {L₁ L₂ : List β}
    (h1 : L₁.IsChain G.Adj) (h2 : L₂.IsChain G.Adj)
    (hlink : ∀ (h1ne : L₁ ≠ []) (h2ne : L₂ ≠ []), G.Adj (L₁.getLast h1ne) (L₂.head h2ne)) :
    (L₁ ++ L₂).IsChain G.Adj := by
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

private lemma sb_isChain_reverse {β : Type*} {G : SimpleGraph β} {L : List β}
    (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp (fun _ _ hadj => hadj.symm))

/-- Replace two distinct indices `i ≠ j` in a path cover `P` by a single merged `G.Adj`-chain `M`
having the same vertices as `P[i] ++ P[j]`, producing a path cover of length `P.length - 1`. -/
private lemma pathCover_merge_two {β : Type*} {G : SimpleGraph β}
    {P : List (List β)} (hP : IsPathCover G P)
    {i j : Fin P.length} (hij : i ≠ j)
    {M : List β} (hMne : M ≠ []) (hMnd : M.Nodup) (hMch : M.IsChain G.Adj)
    (hMmem : ∀ v : β, v ∈ M ↔ v ∈ P[i.1]'i.2 ∨ v ∈ P[j.1]'j.2) :
    ∃ Q : List (List β), IsPathCover G Q ∧ Q.length = P.length - 1 := by
  classical
  let restIdx : List (Fin P.length) := (List.finRange P.length).filter (fun k => decide (k ≠ i ∧ k ≠ j))
  let Q : List (List β) := M :: restIdx.map (fun k => P[k.1]'k.2)
  have hrest_nd : restIdx.Nodup := (List.nodup_finRange P.length).filter _
  have hrest_len : restIdx.length = P.length - 2 := by
    have h1 : restIdx.toFinset = (Finset.univ.erase i).erase j := by
      ext k
      simp only [List.mem_toFinset, restIdx, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    rw [← List.toFinset_card_of_nodup hrest_nd, h1,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hP2 : 2 ≤ P.length := by
    have := i.2; have := j.2; have := Fin.val_ne_of_ne hij; omega
  have hQlen : Q.length = P.length - 1 := by simp [Q, hrest_len]; omega
  -- Disjointness helper for distinct parts of `P`.
  have hdisj_P : ∀ (a b : Fin P.length), a ≠ b → ∀ v, v ∈ P[a.1]'a.2 → v ∈ P[b.1]'b.2 → False := by
    have haux : ∀ (L : List (List β)), L.flatten.Nodup →
        ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b →
          ∀ v, v ∈ L[a]'ha → v ∈ L[b]'hb → False := by
      intro L
      induction L with
      | nil => intro _ _ _ ha; simp at ha
      | cons p rs ih =>
        intro hflat a b ha hb hab v hva hvb
        rw [List.flatten_cons, List.nodup_append] at hflat
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b' =>
            exact hflat.2.2 v hva v
              (List.mem_flatten.mpr ⟨rs[b']'(Nat.lt_of_succ_lt_succ hb), List.getElem_mem _, hvb⟩) rfl
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            exact ih hflat.2.1 a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
              (by omega) v hva hvb
    intro a b hab v hva hvb
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact haux P hP.2.1 a.1 b.1 a.2 b.2 hlt v hva hvb
    · exact haux P hP.2.1 b.1 a.1 b.2 a.2 hgt v hvb hva
  have hpart_nd : ∀ k : Fin P.length, (P[k.1]'k.2).Nodup := by
    have haux : ∀ (L : List (List β)), L.flatten.Nodup → ∀ p ∈ L, p.Nodup := by
      intro L
      induction L with
      | nil => intro _ _ hp; simp at hp
      | cons p rs ih =>
        intro hflat q hq
        rw [List.flatten_cons, List.nodup_append] at hflat
        rcases List.mem_cons.mp hq with rfl | hrs
        · exact hflat.1
        · exact ih hflat.2.1 q hrs
    exact fun k => haux P hP.2.1 _ (List.getElem_mem k.2)
  have hrest_flat_nd : ∀ (ks : List (Fin P.length)), ks.Nodup →
      (ks.map (fun k => P[k.1]'k.2)).flatten.Nodup := by
    intro ks
    induction ks with
    | nil => intro _; exact List.nodup_nil
    | cons k rs ih =>
      intro hnd
      rw [List.map_cons, List.flatten_cons, List.nodup_append]
      refine ⟨hpart_nd k, ih (List.nodup_cons.mp hnd).2, fun a ha b hb hab => ?_⟩
      subst hab
      obtain ⟨p, hp_map, hap⟩ := List.mem_flatten.mp hb
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hp_map
      exact hdisj_P k k' (fun h => (List.nodup_cons.mp hnd).1 (h ▸ hk')) a ha hap
  refine ⟨Q, ⟨?_, ?_, ?_⟩, hQlen⟩
  · intro L hL
    rcases List.mem_cons.mp hL with rfl | hLrest
    · exact ⟨hMne, hMch⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hLrest
      exact hP.1 _ (List.getElem_mem k.2)
  · rw [show Q.flatten = M ++ (restIdx.map (fun k => P[k.1]'k.2)).flatten from rfl, List.nodup_append]
    refine ⟨hMnd, hrest_flat_nd restIdx hrest_nd, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨p, hp_map, hap⟩ := List.mem_flatten.mp hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp_map
    have hkne : k ≠ i ∧ k ≠ j := by simpa [restIdx] using hk
    rcases (hMmem a).mp ha with hai | haj
    · exact hdisj_P i k hkne.1.symm a hai hap
    · exact hdisj_P j k hkne.2.symm a haj hap
  · intro v
    obtain ⟨p, hpP, hvp⟩ := List.mem_flatten.mp (hP.2.2 v)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpP
    rw [show Q.flatten = M ++ (restIdx.map (fun t => P[t.1]'t.2)).flatten from rfl, List.mem_append]
    by_cases hki : (⟨k, hk⟩ : Fin P.length) = i
    · left; exact (hMmem v).mpr (Or.inl (hki ▸ hvp))
    · by_cases hkj : (⟨k, hk⟩ : Fin P.length) = j
      · left; exact (hMmem v).mpr (Or.inr (hkj ▸ hvp))
      · right
        exact List.mem_flatten.mpr ⟨P[k]'hk,
          List.mem_map.mpr ⟨⟨k, hk⟩, by simp [restIdx, hki, hkj], rfl⟩, hvp⟩

/-- **Connected Path-Cover Gap Lemma (`connected_pi_ge_two_alpha_ge_pi_add_one`)**:
Every finite connected graph `G` whose path-cover number is at least `r ≥ 2` contains an
independent set of size `r + 1`. -/
theorem connected_pi_ge_two_alpha_ge_pi_add_one
    (G : SimpleGraph α) (hconn : G.Connected)
    {r : ℕ} (hr : 2 ≤ r)
    (hmin : ∀ Q : List (List α), IsPathCover G Q → r ≤ Q.length) :
    ∃ A : Finset α, G.IsIndepSet (A : Set α) ∧ A.card = r + 1 := by
  classical
  set r₀ := pathCoverNumber G
  obtain ⟨⟨P, hP, hPlen⟩, hPmin⟩ := pathCoverNumber_spec G
  have hr_le : r ≤ r₀ := hmin P hP |> fun h => by omega
  have hr₀_ge2 : 2 ≤ r₀ := by omega
  have hne_i : ∀ i : Fin P.length, P[i.1]'i.2 ≠ [] := fun i => (hP.1 _ (List.getElem_mem i.2)).1
  have hch_i : ∀ i : Fin P.length, (P[i.1]'i.2).IsChain G.Adj := fun i => (hP.1 _ (List.getElem_mem i.2)).2
  let a (i : Fin P.length) : α := (P[i.1]'i.2).head (hne_i i)
  let b (i : Fin P.length) : α := (P[i.1]'i.2).getLast (hne_i i)
  have hdisj_P : ∀ (i j : Fin P.length), i ≠ j → ∀ v, v ∈ P[i.1]'i.2 → v ∈ P[j.1]'j.2 → False := by
    have haux : ∀ (L : List (List α)), L.flatten.Nodup →
        ∀ (x y : ℕ) (hx : x < L.length) (hy : y < L.length), x < y →
          ∀ v, v ∈ L[x]'hx → v ∈ L[y]'hy → False := by
      intro L
      induction L with
      | nil => intro _ _ _ hx; simp at hx
      | cons p rs ih =>
        intro hflat x y hx hy hxy v hvx hvy
        rw [List.flatten_cons, List.nodup_append] at hflat
        cases x with
        | zero =>
          cases y with
          | zero => omega
          | succ y' =>
            exact hflat.2.2 v hvx v
              (List.mem_flatten.mpr ⟨rs[y']'(Nat.lt_of_succ_lt_succ hy), List.getElem_mem _, hvy⟩) rfl
        | succ x' =>
          cases y with
          | zero => omega
          | succ y' =>
            exact ih hflat.2.1 x' y' (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
              (by omega) v hvx hvy
    intro i j hij v hvi hvj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact haux P hP.2.1 i.1 j.1 i.2 j.2 hlt v hvi hvj
    · exact haux P hP.2.1 j.1 i.1 j.2 i.2 hgt v hvj hvi
  have hpart_nd : ∀ i : Fin P.length, (P[i.1]'i.2).Nodup := by
    have haux : ∀ (L : List (List α)), L.flatten.Nodup → ∀ p ∈ L, p.Nodup := by
      intro L
      induction L with
      | nil => intro _ _ hp; simp at hp
      | cons p rs ih =>
        intro hflat q hq
        rw [List.flatten_cons, List.nodup_append] at hflat
        rcases List.mem_cons.mp hq with rfl | hrs
        · exact hflat.1
        · exact ih hflat.2.1 q hrs
    exact fun i => haux P hP.2.1 _ (List.getElem_mem i.2)
  -- Helper: merging two oriented paths contradicts minimality of `r₀`.
  have hno_merge : ∀ (i j : Fin P.length), i ≠ j →
      ∀ (L₁ L₂ : List α) (h1ne : L₁ ≠ []) (h2ne : L₂ ≠ []),
        L₁.Nodup → L₂.Nodup → L₁.IsChain G.Adj → L₂.IsChain G.Adj →
        (∀ v, v ∈ L₁ ↔ v ∈ P[i.1]'i.2) → (∀ v, v ∈ L₂ ↔ v ∈ P[j.1]'j.2) →
        ¬ G.Adj (L₁.getLast h1ne) (L₂.head h2ne) := by
    intro i j hij L₁ L₂ h1ne h2ne h1nd h2nd h1ch h2ch h1mem h2mem hadj
    have hMnd : (L₁ ++ L₂).Nodup := List.nodup_append.mpr ⟨h1nd, h2nd, fun u hu v hv heq =>
      hdisj_P i j hij u ((h1mem u).mp hu) ((h2mem u).mp (heq ▸ hv))⟩
    obtain ⟨Q, hQ, hQlen⟩ := pathCover_merge_two hP hij
      (List.append_ne_nil_of_left_ne_nil h1ne L₂) hMnd
      (sb_isChain_append h1ch h2ch (fun _ _ => hadj))
      (fun v => by rw [List.mem_append, h1mem, h2mem])
    have := hPmin Q hQ
    omega
  -- Claim 1: No endpoint of `P[i]` is adjacent to any endpoint of `P[j]` (`i ≠ j`).
  have hno_aa : ∀ i j : Fin P.length, i ≠ j → ¬ G.Adj (a i) (a j) := fun i j hij hadj => by
    have h1 := hno_merge i j hij (P[i.1]'i.2).reverse (P[j.1]'j.2)
      (by simpa using hne_i i) (hne_i j) (List.nodup_reverse.mpr (hpart_nd i)) (hpart_nd j)
      (sb_isChain_reverse (hch_i i)) (hch_i j) (fun _ => List.mem_reverse) (fun _ => Iff.rfl)
    exact h1 (by simpa [a] using hadj)
  have hno_ba : ∀ i j : Fin P.length, i ≠ j → ¬ G.Adj (b i) (a j) := fun i j hij hadj =>
    hno_merge i j hij (P[i.1]'i.2) (P[j.1]'j.2) (hne_i i) (hne_i j)
      (hpart_nd i) (hpart_nd j) (hch_i i) (hch_i j) (fun _ => Iff.rfl) (fun _ => Iff.rfl) hadj
  -- Case split: does some path `P[i₀]` fail to close into a cycle?
  by_cases hex_open : ∃ i₀ : Fin P.length, a i₀ ≠ b i₀ ∧ ¬ G.Adj (a i₀) (b i₀)
  · obtain ⟨i₀, hab_ne, hab_nadj⟩ := hex_open
    let A₀ : Finset α := insert (b i₀) (Finset.univ.image a)
    have ha_inj : Function.Injective a := fun i j heq => by
      by_contra hij
      have h1 : a i ∈ P[i.1]'i.2 := List.head_mem (hne_i i)
      have h2 : a i ∈ P[j.1]'j.2 := heq ▸ List.head_mem (hne_i j)
      exact hdisj_P i j hij _ h1 h2
    have hb_not : b i₀ ∉ Finset.univ.image a := by
      intro hmem
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hmem
      by_cases hji : j = i₀
      · exact hab_ne (hji ▸ heq)
      · have h1 : a j ∈ P[j.1]'j.2 := List.head_mem (hne_i j)
        have h2 : a j ∈ P[i₀.1]'i₀.2 := heq ▸ List.getLast_mem (hne_i i₀)
        exact hdisj_P j i₀ hji _ h1 h2
    have hA₀_card : A₀.card = r₀ + 1 := by
      rw [Finset.card_insert_of_notMem hb_not, Finset.card_image_of_injective _ ha_inj,
        Finset.card_univ, Fintype.card_fin, hPlen]
    have hA₀_ind : G.IsIndepSet (A₀ : Set α) := by
      intro u hu v hv huv hadj
      simp only [A₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
      rcases hu with rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | ⟨j, rfl⟩
      · exact huv rfl
      · by_cases hji : i₀ = j
        · exact hab_nadj (hji ▸ hadj.symm)
        · exact hno_ba i₀ j hji hadj
      · by_cases hij : i₀ = i
        · exact hab_nadj (hij ▸ hadj)
        · exact hno_ba i₀ i hij hadj.symm
      · exact hno_aa i j (fun h => huv (congrArg a h)) hadj
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (by omega : r + 1 ≤ A₀.card)
    exact ⟨A, hA₀_ind.mono (Finset.coe_subset.mpr hAsub), hAcard⟩
  · -- Every `P[i]` is either a singleton (`a i = b i`) or a Hamiltonian cycle (`G.Adj (a i) (b i)`).
    exfalso
    push Not at hex_open
    -- Helper: open any `P[i]` so it starts at any chosen `w ∈ P[i]`.
    have hopen : ∀ (i : Fin P.length) (w : α), w ∈ P[i.1]'i.2 →
        ∃ (L : List α) (hL : L ≠ []),
          L.Nodup ∧ L.IsChain G.Adj ∧ L.head hL = w ∧ ∀ v, v ∈ L ↔ v ∈ P[i.1]'i.2 := by
      intro i w hw
      by_cases h1 : a i = b i
      · -- Singleton path `[w]`!
        have hlen1 : (P[i.1]'i.2).length = 1 := by
          have hpos : 0 < (P[i.1]'i.2).length := List.length_pos_of_ne_nil (hne_i i)
          have h0 : (P[i.1]'i.2)[0]'hpos = (P[i.1]'i.2)[(P[i.1]'i.2).length - 1]'(by omega) := by
            rw [← List.head_eq_getElem_zero (hne_i i), ← List.getLast_eq_getElem (hne_i i)]; exact h1
          have := (List.Nodup.getElem_inj_iff (hpart_nd i)).mp h0
          omega
        have hsing : P[i.1]'i.2 = [w] := by
          cases hPeq : P[i.1]'i.2 with
          | nil => exact (hne_i i hPeq).elim
          | cons u t =>
            have ht : t = [] := List.eq_nil_of_length_eq_zero (by rw [hPeq, List.length_cons] at hlen1; omega)
            subst ht
            have huw : w = u := by simpa [hPeq] using hw
            subst huw; rfl
        exact ⟨[w], List.cons_ne_nil w [], List.nodup_singleton w, List.isChain_singleton w, rfl,
          fun v => by rw [hsing]⟩
      · have hclose : G.Adj (b i) (a i) := (hex_open i h1).symm
        obtain ⟨L₁, L₂, hPeq⟩ := List.append_of_mem hw
        cases hL1 : L₁ with
        | nil =>
          have hPeq' : P[i.1]'i.2 = w :: L₂ := by simpa [hL1] using hPeq
          exact ⟨P[i.1]'i.2, hne_i i, hpart_nd i, hch_i i, by simp [hPeq'], fun _ => Iff.rfl⟩
        | cons u t =>
          have hL1ne : L₁ ≠ [] := by rw [hL1]; exact List.cons_ne_nil u t
          have hnd_app := List.nodup_append.mp (hPeq ▸ hpart_nd i)
          have hch_app := List.isChain_append.mp (hPeq ▸ hch_i i)
          let L := (w :: L₂) ++ L₁
          have hLne : L ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil w L₂) L₁
          have hLnd : L.Nodup := List.nodup_append.mpr
            ⟨hnd_app.2.1, hnd_app.1, fun x hx y hy => (hnd_app.2.2 y hy x hx).symm⟩
          have ha_eq : a i = L₁.head hL1ne := by
            have : (L₁ ++ w :: L₂).head (hPeq ▸ hne_i i) = L₁.head hL1ne :=
              List.head_append_of_ne_nil hL1ne
            simpa [a, hPeq] using this
          have hb_eq : b i = (w :: L₂).getLast (List.cons_ne_nil w L₂) := by
            have : (L₁ ++ w :: L₂).getLast (hPeq ▸ hne_i i) = (w :: L₂).getLast (List.cons_ne_nil w L₂) :=
              List.getLast_append_of_ne_nil (hPeq ▸ hne_i i) (List.cons_ne_nil w L₂)
            simp [b, hPeq]
          have hLch : L.IsChain G.Adj := by
            refine sb_isChain_append hch_app.2.1 hch_app.1 (fun _ _ => ?_)
            rw [← hb_eq, ← ha_eq]; exact hclose
          exact ⟨L, hLne, hLnd, hLch, rfl, fun v => by simp only [L, hPeq, List.mem_append]; tauto⟩
    -- Since `G` is connected and `r₀ ≥ 2`, there is an edge between `P[0]` and some `P[j]` (`j ≠ 0`).
    let i0 : Fin P.length := ⟨0, by omega⟩
    let i1 : Fin P.length := ⟨1, by omega⟩
    obtain ⟨walk⟩ := hconn (a i0) (a i1)
    have hex_cross : ∀ {x y : α}, G.Walk x y → x ∈ P[0]'(by omega) → y ∉ P[0]'(by omega) →
        ∃ u v : α, u ∈ P[0]'(by omega) ∧ v ∉ P[0]'(by omega) ∧ G.Adj u v := by
      intro x y q
      induction q with
      | nil => intro hx hny; exact (hny hx).elim
      | @cons x z y hxz _ ih =>
        intro hx hny
        by_cases hz : z ∈ P[0]'(by omega)
        · exact ih hz hny
        · exact ⟨x, z, hx, hz, hxz⟩
    have ha1_not0 : a i1 ∉ P[0]'(by omega) := fun h =>
      hdisj_P i0 i1 (by simp [i0, i1, Fin.ext_iff]) (a i1) h (List.head_mem (hne_i i1))
    obtain ⟨u, v, hu0, hvN0, huv⟩ := hex_cross walk (List.head_mem (hne_i i0)) ha1_not0
    obtain ⟨p, hpP, hvp⟩ := List.mem_flatten.mp (hP.2.2 v)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpP
    have hj_ne0 : (⟨j, hj⟩ : Fin P.length) ≠ i0 := fun h => hvN0 (by
      have : j = 0 := congrArg Fin.val h; subst this; exact hvp)
    obtain ⟨L₁, hL₁ne, hL₁nd, hL₁ch, hL₁h, hL₁mem⟩ := hopen i0 u hu0
    obtain ⟨L₂, hL₂ne, hL₂nd, hL₂ch, hL₂h, hL₂mem⟩ := hopen ⟨j, hj⟩ v hvp
    have hcontra := hno_merge i0 ⟨j, hj⟩ hj_ne0.symm L₁.reverse L₂
      (by simpa using hL₁ne) hL₂ne (List.nodup_reverse.mpr hL₁nd) hL₂nd
      (sb_isChain_reverse hL₁ch) hL₂ch (fun w => by rw [List.mem_reverse, hL₁mem]) hL₂mem
    exact hcontra (by simpa [hL₁h, hL₂h] using huv)

/-- **Separator-Join `sc(G) ≤ 1` `gap ≥ +2` Barrier (`sc1_separatorJoin_tree_ge_kappa_add_four`)**:
If `S : Finset α` satisfies `vertexConnectivity G ≤ S.card`, `c(G - S) ≤ S.card + 1`,
`S.card + 2 ≤ ∑ C, pathCoverNumber (G.induce C)`, and some `x ∈ S` is adjacent to every vertex
outside `S`, then `G` contains an induced star of size `≥ S.card + 4 ≥ vertexConnectivity G + 4`
(`gap ≥ +2`). -/
theorem sc1_separatorJoin_tree_ge_kappa_add_four
    (G : SimpleGraph α)
    (S : Finset α)
    (hsep : vertexConnectivity G ≤ S.card)
    (hsc1 : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1)
    (hpi : open scoped Classical in
      let H := G.induce ((S : Set α)ᶜ)
      letI : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
      let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
      S.card + 2 ≤ ∑ C : H.ConnectedComponent,
        pathCoverNumber (G.induce {v : α | ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = C}))
    (huniv : ∃ x ∈ S, ∀ v : α, v ∉ S → G.Adj x v) :
    vertexConnectivity G + 4 ≤ largestInducedTreeSize G := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let Comp := H.ConnectedComponent
  have hfin : Finite Comp := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype Comp := Fintype.ofFinite Comp
  have hcardC : Fintype.card Comp = Nat.card Comp := (Nat.card_eq_fintype_card (α := Comp)).symm
  let VComp (C : Comp) : Set α := {v : α | ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = C}
  let GComp (C : Comp) : SimpleGraph ↥(VComp C) := G.induce (VComp C)
  have hGComp_conn : ∀ C : Comp, (GComp C).Connected := by
    intro C
    obtain ⟨v₀, hv₀⟩ := Quot.exists_rep C
    have : Nonempty ↥(VComp C) := ⟨⟨v₀.1, ⟨v₀.2, hv₀⟩⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨haNS, haC⟩ := a.2
    obtain ⟨hbNS, hbC⟩ := b.2
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (haC.trans hbC.symm)
    have hlift : ∀ {u w : ↥((S : Set α)ᶜ)} (q : H.Walk u w) (huC : H.connectedComponentMk u = C),
        (GComp C).Reachable ⟨u.1, ⟨u.2, huC⟩⟩
          ⟨w.1, ⟨w.2, (SimpleGraph.ConnectedComponent.eq.mpr ⟨q⟩).symm.trans huC⟩⟩ := by
      intro u w q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons u z w huz q' ih =>
        intro huC
        have hzC : H.connectedComponentMk z = C :=
          (SimpleGraph.ConnectedComponent.eq.mpr huz.reachable).symm.trans huC
        have hadjC : (GComp C).Adj ⟨u.1, ⟨u.2, huC⟩⟩ ⟨z.1, ⟨z.2, hzC⟩⟩ := huz
        exact hadjC.reachable.trans (ih hzC)
    have h1 := hlift p haC
    convert h1
  -- For every `C`, `GComp C` has an independent set of size `π(C)` (and `π(C) + 1` whenever `2 ≤ π(C)`!).
  have hInd_C : ∀ C : Comp, ∃ A : Finset α, (∀ v ∈ A, v ∈ VComp C) ∧ G.IsIndepSet (A : Set α) ∧
      A.card = pathCoverNumber (GComp C) + (if 2 ≤ pathCoverNumber (GComp C) then 1 else 0) := by
    intro C
    by_cases h2 : 2 ≤ pathCoverNumber (GComp C)
    · obtain ⟨As, hAs_ind, hAs_card⟩ :=
        connected_pi_ge_two_alpha_ge_pi_add_one (GComp C) (hGComp_conn C) h2
          (pathCoverNumber_spec (GComp C)).2
      refine ⟨As.image Subtype.val,
        fun v hv => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv; exact u.2,
        fun u hu v hv huv hadj => by
          obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
          obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
          exact hAs_ind hu' hv' (fun h => huv (congrArg Subtype.val h)) hadj, ?_⟩
      rw [Finset.card_image_of_injective As Subtype.val_injective, hAs_card]; simp [h2]
    · obtain ⟨v₀, hv₀⟩ := Quot.exists_rep C
      have : Nonempty ↥(VComp C) := ⟨⟨v₀.1, ⟨v₀.2, hv₀⟩⟩⟩
      have h1 : 1 ≤ pathCoverNumber (GComp C) := one_le_pathCoverNumber (GComp C)
      have hpi1 : pathCoverNumber (GComp C) = 1 := by omega
      refine ⟨{v₀.1}, fun v hv => by rw [Finset.mem_singleton.mp hv]; exact ⟨v₀.2, hv₀⟩,
        fun u hu v hv huv _ => (huv ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)).elim,
        ?_⟩
      simp [hpi1]
  -- At least one component `C*` has `2 ≤ pathCoverNumber (GComp C*)` (since `∑ π(C) ≥ |S| + 2 > |S| + 1 ≥ |Comp|`).
  have hex_ge2 : ∃ C : Comp, 2 ≤ pathCoverNumber (GComp C) := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ C : Comp, pathCoverNumber (GComp C) ≤ Fintype.card Comp := by
      calc ∑ C : Comp, pathCoverNumber (GComp C)
          ≤ ∑ _C : Comp, 1 := Finset.sum_le_sum (fun C _ => by have := hall C; omega)
        _ = Fintype.card Comp := by simp
    have hsc1' : Nat.card Comp ≤ S.card + 1 := hsc1
    have hpi' : S.card + 2 ≤ ∑ C : Comp, pathCoverNumber (GComp C) := by convert hpi
    omega
  obtain ⟨Cstar, hCstar⟩ := hex_ge2
  let AC (C : Comp) : Finset α := (hInd_C C).choose
  have hAC_mem : ∀ C v, v ∈ AC C → v ∈ VComp C := fun C => (hInd_C C).choose_spec.1
  have hAC_ind : ∀ C, G.IsIndepSet (AC C : Set α) := fun C => (hInd_C C).choose_spec.2.1
  have hAC_card : ∀ C, (AC C).card = pathCoverNumber (GComp C) +
      (if 2 ≤ pathCoverNumber (GComp C) then 1 else 0) := fun C => (hInd_C C).choose_spec.2.2
  let A : Finset α := Finset.univ.biUnion AC
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset Comp) : Set Comp) AC := by
    intro C₁ _ C₂ _ hne
    change Disjoint (AC C₁) (AC C₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨hv1NS, hmk1⟩ := hAC_mem C₁ v hv1
    obtain ⟨hv2NS, hmk2⟩ := hAC_mem C₂ v hv2
    exact hne (hmk1.symm.trans hmk2)
  have hA_ind : G.IsIndepSet (A : Set α) := by
    intro u hu v hv huv hadj
    obtain ⟨C₁, _, hu1⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
    obtain ⟨C₂, _, hv2⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
    by_cases hC : C₁ = C₂
    · exact hAC_ind C₁ hu1 (hC ▸ hv2) huv hadj
    · obtain ⟨huNS, hmk1⟩ := hAC_mem C₁ u hu1
      obtain ⟨hvNS, hmk2⟩ := hAC_mem C₂ v hv2
      have hHadj : H.Adj ⟨u, huNS⟩ ⟨v, hvNS⟩ := hadj
      exact hC (hmk1.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hHadj.reachable).trans hmk2))
  have hA_card : S.card + 3 ≤ A.card := by
    rw [Finset.card_biUnion hpw]
    have hsum_eq : ∑ C : Comp, (AC C).card =
        (∑ C : Comp, pathCoverNumber (GComp C)) +
        (∑ C : Comp, if 2 ≤ pathCoverNumber (GComp C) then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun C _ => hAC_card C)
    have hbonus : 1 ≤ ∑ C : Comp, (if 2 ≤ pathCoverNumber (GComp C) then 1 else 0) := by
      calc 1 = (if 2 ≤ pathCoverNumber (GComp Cstar) then 1 else 0) := by simp [hCstar]
        _ ≤ ∑ C : Comp, (if 2 ≤ pathCoverNumber (GComp C) then 1 else 0) :=
            Finset.single_le_sum (f := fun C => if 2 ≤ pathCoverNumber (GComp C) then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ Cstar)
    have hpi' : S.card + 2 ≤ ∑ C : Comp, pathCoverNumber (GComp C) := by convert hpi
    omega
  obtain ⟨x, _, hx_all⟩ := huniv
  have hxA : ∀ v ∈ A, G.Adj x v := fun v hv => by
    obtain ⟨C, _, hvC⟩ := Finset.mem_biUnion.mp hv
    exact hx_all v (hAC_mem C v hvC).1
  have hstar := card_add_one_le_largestInducedTreeSize_of_star x A hxA hA_ind
  omega

/-- **Matching-`B` Generalized Jung Split `gap ≥ +2` Barrier (`generalizedJung_split_tree_ge_kappa_add_four`)**:
For **every** split graph `G = (K, I)` with `κ(G) ≥ 2`, partition `K = A ⊔ B` (`|B| ≥ 3`),
`W ⊆ I` (`|W| ≥ |A|`, no edges from `W` to `B`), and matching witnesses `u b ∈ I \ W` (`b ∈ B`)
satisfying `N_B(u b) = {b}`, we have `vertexConnectivity G + 4 ≤ largestInducedTreeSize G`
(`gap ≥ +2`). -/
theorem generalizedJung_split_tree_ge_kappa_add_four [Nontrivial α]
    (G : SimpleGraph α) {K I A B W : Finset α}
    (hS : IsSplitGraph G K I)
    (hk2 : 2 ≤ vertexConnectivity G)
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = K)
    (hB3 : 3 ≤ B.card)
    (hWI : W ⊆ I) (hWa : A.card ≤ W.card)
    (hWN : ∀ w ∈ W, ∀ b ∈ B, ¬ G.Adj w b)
    (u : α → α)
    (hu_mem : ∀ b ∈ B, u b ∈ I \ W)
    (hu_nbB : ∀ b ∈ B, ∀ b' ∈ B, G.Adj (u b) b' ↔ b' = b) :
    vertexConnectivity G + 4 ≤ largestInducedTreeSize G := by
  classical
  set k := vertexConnectivity G
  by_contra hlt
  have htree : largestInducedTreeSize G ≤ k + 3 := by omega
  have hu_inj : Set.InjOn u (B : Set α) := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 : G.Adj (u b₁) b₁ := (hu_nbB b₁ hb₁ b₁ hb₁).mpr rfl
    exact (hu_nbB b₂ hb₂ b₁ hb₁).mp (heq ▸ h1)
  let U : Finset α := B.image u
  have hUcard : U.card = B.card := Finset.card_image_of_injOn hu_inj
  have hUI : U ⊆ I := fun v hv => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_sdiff.mp (hu_mem b hb)).1
  have hWU_disj : Disjoint W U := by
    rw [Finset.disjoint_right]
    intro v hvU hvW
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hvU
    exact (Finset.mem_sdiff.mp (hu_mem b hb)).2 hvW
  have hI2 : 2 ≤ I.card := by
    have := Finset.card_le_card hUI; omega
  have hAK : A ⊆ K := hAB_union ▸ Finset.subset_union_left
  have hBK : B ⊆ K := hAB_union ▸ Finset.subset_union_right
  -- Step 1: Bound `(W.filter (G.Adj x)).card` for every `x ∈ A`.
  have hx_bound : ∀ x ∈ A,
      (W.filter (G.Adj x)).card ≤ k ∧
      ((U.filter (G.Adj x)).Nonempty → (W.filter (G.Adj x)).card ≤ k - 1) := by
    intro x hxA
    let Lx : Finset α := (W ∪ U).filter (G.Adj x)
    have hLx_split : Lx.card = (W.filter (G.Adj x)).card + (U.filter (G.Adj x)).card := by
      have hd : Disjoint (W.filter (G.Adj x)) (U.filter (G.Adj x)) :=
        hWU_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.card_union_of_disjoint hd, ← Finset.filter_union]
    by_cases hallU : ∀ b ∈ B, G.Adj x (u b)
    · -- `x` sees all `b ≥ 3` vertices of `U`: star at `x` gives `1 + d_W(x) + b ≤ k + 3`.
      have hUall : U.filter (G.Adj x) = U := by
        rw [Finset.filter_eq_self]
        intro v hv; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv; exact hallU b hb
      have hLxI : Lx ⊆ I := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.union_subset hWI hUI)
      have hstar := card_add_one_le_largestInducedTreeSize_of_star x Lx
        (fun v hv => (Finset.mem_filter.mp hv).2) (hS.indep.mono (Finset.coe_subset.mpr hLxI))
      rw [hLx_split, hUall, hUcard] at hstar
      exact ⟨by omega, fun _ => by omega⟩
    · -- `∃ b₀ ∈ B, ¬ G.Adj x (u b₀)`: double-star on `(x, b₀)` with leaves `Lx` and `{u b₀}`!
      push Not at hallU
      obtain ⟨b₀, hb₀B, hnxu⟩ := hallU
      have hxb₀_ne : x ≠ b₀ := fun h => Finset.disjoint_left.mp hAB_disj hxA (h ▸ hb₀B)
      have hxb₀ : G.Adj x b₀ := hS.clique (hAK hxA) (hBK hb₀B) hxb₀_ne
      have hLxI : Lx ⊆ I := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.union_subset hWI hUI)
      have hub₀I : u b₀ ∈ I := (Finset.mem_sdiff.mp (hu_mem b₀ hb₀B)).1
      have hno_b₀_Lx : ∀ v ∈ Lx, ¬ G.Adj b₀ v := by
        intro v hv hbv
        obtain ⟨hvWU, hxv⟩ := Finset.mem_filter.mp hv
        rcases Finset.mem_union.mp hvWU with hvW | hvU
        · exact hWN v hvW b₀ hb₀B hbv.symm
        · obtain ⟨b', hb'B, rfl⟩ := Finset.mem_image.mp hvU
          have heq : b₀ = b' := (hu_nbB b' hb'B b₀ hb₀B).mp hbv.symm
          exact hnxu (heq ▸ hxv)
      have hT := isTree_induce_doubleStar hxb₀ Lx {u b₀}
        (fun h => hS.not_mem_I_of_mem_K (hAK hxA) (hLxI h))
        (fun h => hS.not_mem_I_of_mem_K (hBK hb₀B) (hLxI h))
        (by simp; exact fun h => hS.not_mem_I_of_mem_K (hAK hxA) (h ▸ hub₀I))
        (by simp; exact fun h => hS.not_mem_I_of_mem_K (hBK hb₀B) (h ▸ hub₀I))
        (fun v hv => (Finset.mem_filter.mp hv).2)
        hno_b₀_Lx
        (fun v hv => by rw [Finset.mem_singleton.mp hv]; exact ((hu_nbB b₀ hb₀B b₀ hb₀B).mpr rfl).symm)
        (fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hnxu)
        (hS.indep.mono (by
          intro v hv
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton] at hv
          rcases hv with hv1 | rfl
          · exact hLxI hv1
          · exact hub₀I))
      have hle := card_le_largestInducedTreeSize hT
      have hub₀_not_Lx : u b₀ ∉ Lx := fun h => hnxu (Finset.mem_filter.mp h).2
      have hcard_T : (insert x (insert b₀ (Lx ∪ {u b₀}))).card = Lx.card + 3 := by
        have hx_not : x ∉ insert b₀ (Lx ∪ {u b₀}) := by
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
          rintro (rfl | h | rfl)
          · exact hxb₀_ne rfl
          · exact hS.not_mem_I_of_mem_K (hAK hxA) (hLxI h)
          · exact hS.not_mem_I_of_mem_K (hAK hxA) hub₀I
        have hb_not : b₀ ∉ Lx ∪ {u b₀} := by
          simp only [Finset.mem_union, Finset.mem_singleton]
          rintro (h | h)
          · exact hS.not_mem_I_of_mem_K (hBK hb₀B) (hLxI h)
          · exact hS.not_mem_I_of_mem_K (hBK hb₀B) (h ▸ hub₀I)
        rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hb_not,
          Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hub₀_not_Lx),
          Finset.card_singleton]
      rw [hcard_T, hLx_split] at hle
      exact ⟨by omega, fun hne => by have := Finset.Nonempty.card_pos hne; omega⟩
  -- Step 2: Pick `b₁ ∈ B`; `u b₁` has at least `k - 1 ≥ 1` neighbors in `A`, each strictly saving `1`!
  obtain ⟨b₁, hb₁B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hub₁_deg : k ≤ (K.filter (G.Adj (u b₁))).card :=
    split_vertexConnectivity_le_deg hS hI2 (Finset.mem_sdiff.mp (hu_mem b₁ hb₁B)).1
  have hK_split : (K.filter (G.Adj (u b₁))).card =
      (A.filter (G.Adj (u b₁))).card + (B.filter (G.Adj (u b₁))).card := by
    rw [← hAB_union, Finset.filter_union,
      Finset.card_union_of_disjoint (hAB_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hB_filt : B.filter (G.Adj (u b₁)) = {b₁} := by
    ext b'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hb'B, hadj⟩ => (hu_nbB b₁ hb₁B b' hb'B).mp hadj,
      fun h => by rw [h]; exact ⟨hb₁B, (hu_nbB b₁ hb₁B b₁ hb₁B).mpr rfl⟩⟩
  rw [hB_filt, Finset.card_singleton] at hK_split
  let A₁ : Finset α := A.filter (G.Adj (u b₁))
  have hA₁_pos : 1 ≤ A₁.card := by change 1 ≤ (A.filter (G.Adj (u b₁))).card; omega
  -- Step 3: Double-counting edges between `A` and `W` yields `A.card * k < A.card * k`, contradiction!
  have hsum_eq : ∑ x ∈ A, (W.filter (G.Adj x)).card = ∑ w ∈ W, (A.filter (G.Adj w)).card := by
    calc ∑ x ∈ A, (W.filter (G.Adj x)).card
        = ∑ x ∈ A, ∑ w ∈ W, (if G.Adj x w then 1 else 0) :=
          Finset.sum_congr rfl (fun x _ => Finset.card_filter _ W)
      _ = ∑ w ∈ W, ∑ x ∈ A, (if G.Adj w x then 1 else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun x _ => by
            simp [G.adj_comm]))
      _ = ∑ w ∈ W, (A.filter (G.Adj w)).card :=
          Finset.sum_congr rfl (fun w _ => (Finset.card_filter _ A).symm)
  have hsum_lower : A.card * k ≤ ∑ w ∈ W, (A.filter (G.Adj w)).card := by
    calc A.card * k ≤ W.card * k := Nat.mul_le_mul_right k hWa
      _ = ∑ _w ∈ W, k := by simp
      _ ≤ ∑ w ∈ W, (A.filter (G.Adj w)).card := Finset.sum_le_sum (fun w hw => by
          have hKw := split_vertexConnectivity_le_deg hS hI2 (hWI hw)
          have heq : K.filter (G.Adj w) = A.filter (G.Adj w) := by
            ext x
            simp only [Finset.mem_filter, ← hAB_union, Finset.mem_union]
            exact ⟨fun ⟨hxAB, hwx⟩ => ⟨hxAB.resolve_right (fun hxB => hWN w hw x hxB hwx), hwx⟩,
              fun ⟨hxA, hwx⟩ => ⟨Or.inl hxA, hwx⟩⟩
          rwa [heq] at hKw)
  have hsum_upper : ∑ x ∈ A, (W.filter (G.Adj x)).card + A₁.card ≤ A.card * k := by
    have hsplit_A : ∑ x ∈ A₁, (W.filter (G.Adj x)).card +
        ∑ x ∈ A.filter (fun x => ¬ G.Adj (u b₁) x), (W.filter (G.Adj x)).card =
        ∑ x ∈ A, (W.filter (G.Adj x)).card :=
      Finset.sum_filter_add_sum_filter_not A (G.Adj (u b₁)) (fun x => (W.filter (G.Adj x)).card)
    have h1 : ∑ x ∈ A₁, (W.filter (G.Adj x)).card + A₁.card ≤ A₁.card * k := by
      have hstep : ∑ x ∈ A₁, ((W.filter (G.Adj x)).card + 1) ≤ ∑ _x ∈ A₁, k :=
        Finset.sum_le_sum (fun x hx => by
          have hxA := (Finset.mem_filter.mp hx).1
          have hxu := (Finset.mem_filter.mp hx).2
          have hlt1 := (hx_bound x hxA).2 ⟨u b₁, Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨b₁, hb₁B, rfl⟩, hxu.symm⟩⟩
          omega)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        mul_one] at hstep
      exact hstep
    have h2 : ∑ x ∈ A.filter (fun x => ¬ G.Adj (u b₁) x), (W.filter (G.Adj x)).card ≤
        (A.filter (fun x => ¬ G.Adj (u b₁) x)).card * k := by
      calc ∑ x ∈ A.filter (fun x => ¬ G.Adj (u b₁) x), (W.filter (G.Adj x)).card
          ≤ ∑ _x ∈ A.filter (fun x => ¬ G.Adj (u b₁) x), k :=
            Finset.sum_le_sum (fun x hx => (hx_bound x (Finset.mem_filter.mp hx).1).1)
        _ = (A.filter (fun x => ¬ G.Adj (u b₁) x)).card * k := by simp
    have hcard_add := Finset.card_filter_add_card_filter_not (s := A) (G.Adj (u b₁))
    have hmul_eq : A₁.card * k + (A.filter (fun x => ¬ G.Adj (u b₁) x)).card * k = A.card * k := by
      rw [← Nat.add_mul, hcard_add]
    omega
  omega

end SeparatorGapBarriers

end WOW199
