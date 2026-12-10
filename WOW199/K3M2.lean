/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.K3Structure
public import WOW199.K3FanCover
public import WOW199.K3Assembly
public import WOW199.K3Classification
public import WOW199.K3UniversalTools

/-!
# Module 1: Complete Closure of the `m = 2` Regime (`κ(G) ≥ 3`, `tree(G) ≤ 5`, `|I| ≥ 5`)

Proves `k3_m2_hasHamiltonianPath`: every `3`-connected finite simple graph `G` with
`largestInducedTreeSize G ≤ 5` (assuming smaller `3`-connected induced subgraphs are traceable)
that admits a maximum independent set `I` of size `|I| ≥ 5` with `max_{x ∉ I} |N(x) ∩ I| = 2`
has a Hamiltonian path.

## Structure
- **Section 1**: Shared `m = 2` definitions (`h2Graph`, `s1Set`, `s2Set`), clique-list helpers,
  connectivity separation helper, and tagged-list `count` / `Nodup` infrastructure.
- **Section 2 (Step 1.1)**: `m2_single_component` — all edges of `H₂` lie in one connected
  component.
- **Section 3 (Step 1.2, Lemma M1.2)**: `m2_p4_forced_edges`, `m2_no_P5`,
  `m2_p4_vertex_attach`, and `m2_no_Iout_of_P4`.
- **Section 4 (Subcase M2-Ia)**: `m2_doubleStar_hasHamiltonianPath`.
- **Section 5 (Subcase M2-Ib)**: `m2_k3Star_hasHamiltonianPath`.
- **Section 6 (Subcase M2-IIb)**: `m2_twoCluster_star_hasHamiltonianPath`.
- **Section 7 (Subcase M2-IIc)**: `m2_oneCluster_star_hasHamiltonianPath` (Full Star and
  `r-Star + {c}`, including exact handling of a unique `S₁(a₀)`-linked local star-leaf).
- **Section 8**: Headline theorem `k3_m2_hasHamiltonianPath`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Shared `m = 2` Definitions and Combinatorial Helpers -/

/-- The auxiliary graph `H₂` whose edges are pairs `{a, b} ⊆ I` occurring as `indepNbhd G I x`
for some `x ∉ I`. Vertices outside `I` are isolated. -/
private def h2Graph {α : Type*} [DecidableEq α] (G : SimpleGraph α) (I : Finset α) :
    SimpleGraph α where
  Adj a b := a ∈ I ∧ b ∈ I ∧ a ≠ b ∧ ∃ x : α, x ∉ I ∧ indepNbhd G I x = {a, b}
  symm := ⟨fun a b ⟨ha, hb, hab, x, hx, hM⟩ =>
    ⟨hb, ha, hab.symm, x, hx, hM.trans (Finset.pair_comm a b)⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- `S₁(a) = {u ∉ I | indepNbhd G I u = {a}}`. -/
private noncomputable def s1Set {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I : Finset α) (a : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun u => u ∉ I ∧ indepNbhd G I u = {a})

/-- `S₂(a, b) = {u ∉ I | indepNbhd G I u = {a, b}}`. -/
private noncomputable def s2Set {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I : Finset α) (a b : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun u => u ∉ I ∧ indepNbhd G I u = {a, b})

private lemma mem_s1Set {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {a u : α} :
    u ∈ s1Set G I a ↔ u ∉ I ∧ indepNbhd G I u = {a} := by
  classical
  simp [s1Set]

private lemma mem_s2Set {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {a b u : α} :
    u ∈ s2Set G I a b ↔ u ∉ I ∧ indepNbhd G I u = {a, b} := by
  classical
  simp [s2Set]

private lemma s1_adj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {a u : α} (hu : u ∈ s1Set G I a) :
    G.Adj u a :=
  (mem_indepNbhd.mp ((mem_s1Set.mp hu).2.symm ▸ Finset.mem_singleton_self a)).2

private lemma s1_not_adj_I {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {a u c : α} (hu : u ∈ s1Set G I a)
    (hcI : c ∈ I) (hca : c ≠ a) : ¬G.Adj u c := by
  intro hadj
  have hm : c ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hcI, hadj⟩
  rw [(mem_s1Set.mp hu).2, Finset.mem_singleton] at hm
  exact hca hm

private lemma s2_adj_left {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {a b x : α} (hx : x ∈ s2Set G I a b) :
    G.Adj x a :=
  (mem_indepNbhd.mp ((mem_s2Set.mp hx).2.symm ▸ Finset.mem_insert_self a {b})).2

private lemma s2_adj_right {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {a b x : α} (hx : x ∈ s2Set G I a b) :
    G.Adj x b :=
  (mem_indepNbhd.mp ((mem_s2Set.mp hx).2.symm ▸
    Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2

private lemma s2_not_adj_I {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {a b x c : α} (hx : x ∈ s2Set G I a b)
    (hcI : c ∈ I) (hca : c ≠ a) (hcb : c ≠ b) : ¬G.Adj x c := by
  intro hadj
  have hm : c ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨hcI, hadj⟩
  rw [(mem_s2Set.mp hx).2] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact hca rfl
  · exact hcb rfl

private lemma s2_comm {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {a b x : α} (hx : x ∈ s2Set G I a b) :
    x ∈ s2Set G I b a :=
  mem_s2Set.mpr ⟨(mem_s2Set.mp hx).1, (mem_s2Set.mp hx).2.trans (Finset.pair_comm a b)⟩

private lemma I_ne_S {α : Type*} {I : Finset α} {a x : α} (ha : a ∈ I) (hx : x ∉ I) : a ≠ x :=
  fun h => hx (h ▸ ha)

private lemma S_ne_I {α : Type*} {I : Finset α} {a x : α} (hx : x ∉ I) (ha : a ∈ I) : x ≠ a :=
  fun h => hx (h.symm ▸ ha)

private lemma s1_ne_s1 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {a b u v : α}
    (hu : u ∈ s1Set G I a) (hv : v ∈ s1Set G I b) (hab : a ≠ b) : u ≠ v := by
  intro h
  subst h
  exact hab (Finset.singleton_injective ((mem_s1Set.mp hu).2.symm.trans (mem_s1Set.mp hv).2))

private lemma s2_ne_s1 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {a b c x u : α}
    (hab : a ≠ b) (hx : x ∈ s2Set G I a b) (hu : u ∈ s1Set G I c) : x ≠ u := by
  intro h
  subst h
  have heq : ({a, b} : Finset α) = {c} := (mem_s2Set.mp hx).2.symm.trans (mem_s1Set.mp hu).2
  have hc := congrArg Finset.card heq
  rw [Finset.card_pair hab, Finset.card_singleton] at hc
  omega

private lemma s2_ne_s2_of_not_mem {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {a b c d x y : α}
    (hx : x ∈ s2Set G I a b) (hy : y ∈ s2Set G I c d)
    (hac : a ≠ c) (had : a ≠ d) : x ≠ y := by
  intro h
  subst h
  have hm : a ∈ ({c, d} : Finset α) := by
    rw [← (mem_s2Set.mp hy).2, (mem_s2Set.mp hx).2]
    exact Finset.mem_insert_self a {b}
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact hac rfl
  · exact had rfl

private lemma exists_pair_of_card_eq_two {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 2) : ∃ a b : α, a ≠ b ∧ s = {a, b} := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  refine ⟨a, b, hab, (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
    (by rw [Finset.card_pair hab, hs])).symm⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

private lemma s2_disj_not_adj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x y : α} (hx : x ∉ I) (hy : y ∉ I)
    (hMx : (indepNbhd G I x).card = 2) (hMy : (indepNbhd G I y).card = 2)
    (hdisj : Disjoint (indepNbhd G I x) (indepNbhd G I y)) : ¬G.Adj x y := by
  intro hxy
  have hbd := (indepNbhd_symmDiff_bounds ht5 hIind hx hy hxy.ne).1 hxy
  dsimp only at hbd
  rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm] at hbd
  omega

private lemma s2Set_disj_not_adj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {a b c d x y : α} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hx : x ∈ s2Set G I a b) (hy : y ∈ s2Set G I c d) : ¬G.Adj x y := by
  have hx' := mem_s2Set.mp hx
  have hy' := mem_s2Set.mp hy
  refine s2_disj_not_adj ht5 hIind hx'.1 hy'.1
    (by rw [hx'.2, Finset.card_pair hab]) (by rw [hy'.2, Finset.card_pair hcd]) ?_
  rw [hx'.2, hy'.2, Finset.disjoint_left]
  intro w hw1 hw2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
  rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
  · exact hac h
  · exact had h
  · exact hbc h
  · exact hbd h

/-- If a nonempty set `K` is disjoint from `F`, misses `a₀ ∉ F`, and has all its `G`-neighbors
inside `K ∪ F`, then `3 ≤ F.card` in any `3`-connected graph. -/
private lemma card_ge_three_of_isolated_block {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h3 : 3 ≤ vertexConnectivity G)
    {K F : Finset α} {a₀ : α} (hKne : K.Nonempty) (ha₀K : a₀ ∉ K) (ha₀F : a₀ ∉ F)
    (hdisj : Disjoint K F)
    (hisol : ∀ u ∈ K, ∀ w : α, G.Adj u w → w ∈ K ∨ w ∈ F) :
    3 ≤ F.card := by
  by_contra hlt
  have hconn := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := F) (by omega)
  obtain ⟨u₀, hu₀K⟩ := hKne
  have hu₀F : u₀ ∉ F := Finset.disjoint_left.mp hdisj hu₀K
  obtain ⟨p⟩ := hconn ⟨u₀, hu₀F⟩ ⟨a₀, ha₀F⟩
  have hstay : ∀ {x y : ↥((F : Set α)ᶜ)},
      (G.induce ((F : Set α)ᶜ)).Walk x y → x.1 ∈ K → y.1 ∈ K := by
    intro x y q
    induction q with
    | nil => intro h; exact h
    | @cons u v _ huv _ ih =>
      intro huK
      apply ih
      rcases hisol u.1 huK v.1 huv with hvK | hvF
      · exact hvK
      · exact (v.2 hvF).elim
  exact ha₀K (hstay p hu₀K)

/-- In a connected graph, any proper nonempty vertex set `U` has an edge to its complement. -/
private lemma exists_edge_of_connected_partition {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} (hconn : G.Connected) {U : Finset α} {u₀ v₀ : α}
    (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∉ U) :
    ∃ u ∈ U, ∃ v ∉ U, G.Adj u v := by
  obtain ⟨p⟩ := hconn u₀ v₀
  have haux : ∀ {a b : α}, G.Walk a b → a ∈ U → b ∉ U → ∃ u ∈ U, ∃ v ∉ U, G.Adj u v := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons x y _ hxy _ ih =>
      intro hx hz
      by_cases hy : y ∈ U
      · exact ih hy hz
      · exact ⟨x, hx, y, hy, hxy⟩
  exact haux p hu₀ hv₀

/-- A vertex `c ∈ I` with no `H₂`-neighbors is a pure `S₁`-leaf when `∀ x ∉ I, |M(x)| ≤ 2`. -/
private lemma pureS1_of_no_h2_adj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {c : α} (hcI : c ∈ I) (hno : ∀ a : α, ¬(h2Graph G I).Adj c a) :
    ∀ x : α, x ∉ I → G.Adj x c → indepNbhd G I x = {c} := by
  intro x hxI hxc
  have hcM : c ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨hcI, hxc⟩
  have h1 := (indepNbhd_card_bounds ht5 hIind hImax hxI).1
  have h2 := hle2 x hxI
  by_cases hc1 : (indepNbhd G I x).card = 1
  · exact Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hcM, fun w hw => Finset.card_le_one.mp (by omega) w hw c hcM⟩
  · exfalso
    have hc2 : (indepNbhd G I x).card = 2 := by omega
    obtain ⟨a, b, hab, hMeq⟩ := exists_pair_of_card_eq_two hc2
    have haI : a ∈ I := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_self a {b})).1
    have hbI : b ∈ I := (mem_indepNbhd.mp (hMeq.symm ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    have hc_ab : c = a ∨ c = b := by
      rw [hMeq] at hcM
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hcM
    rcases hc_ab with rfl | rfl
    · exact hno b ⟨haI, hbI, hab, x, hxI, hMeq⟩
    · exact hno a ⟨hbI, haI, hab.symm, x, hxI, hMeq.trans (Finset.pair_comm a c)⟩

/-- Enumerate a clique `K` starting at `u` and ending at `v` (`u ≠ v`). -/
private lemma clique_list_start_end {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K : Finset α}
    (hKcl : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    {u v : α} (hu : u ∈ K) (hv : v ∈ K) (huv : u ≠ v) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ (∀ z, z ∈ L ↔ z ∈ K) ∧
      L.head hL = u ∧ L.getLast hL = v := by
  let M := ((K.erase u).erase v).toList
  let L := u :: (M ++ [v])
  have hMu : u ∉ M := fun h =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2).1 rfl
  have hMv : v ∉ M := fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl
  have hLnd : L.Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_append.mpr ⟨Finset.nodup_toList _, List.nodup_singleton v, fun a ha b hb hab => by
        subst hab; exact hMv (List.mem_singleton.mp hb ▸ ha)⟩⟩
    rcases List.mem_append.mp h with h1 | h2
    · exact hMu h1
    · exact huv (List.mem_singleton.mp h2)
  have hLmem : ∀ z, z ∈ L ↔ z ∈ K := fun z => by
    simp only [L, M, List.mem_cons, List.mem_append, Finset.mem_toList, Finset.mem_erase,
      List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ⟨_, _, hzK⟩ | rfl)
      · exact hu
      · exact hzK
      · exact hv
    · intro hzK
      by_cases h1 : z = u
      · exact Or.inl h1
      · by_cases h2 : z = v
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl ⟨h2, h1, hzK⟩)
  have hLch : L.IsChain G.Adj := isChain_of_clique_list hKcl hLnd (fun z hz => (hLmem z).mp hz)
  have hLne : L ≠ [] := List.cons_ne_nil _ _
  refine ⟨L, hLne, hLnd, hLch, hLmem, rfl, ?_⟩
  have hMv_ne : M ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  dsimp only [L]
  rw [List.getLast_cons hMv_ne, List.getLast_append_of_ne_nil hMv_ne (List.cons_ne_nil _ _),
    List.getLast_singleton]

/-- Enumerate a clique `K` ending at `v ∈ K`. -/
private lemma clique_list_end {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K : Finset α}
    (hKcl : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    {v : α} (hv : v ∈ K) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ (∀ z, z ∈ L ↔ z ∈ K) ∧ L.getLast hL = v := by
  let M := (K.erase v).toList
  let L := M ++ [v]
  have hMv : v ∉ M := fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl
  have hLnd : L.Nodup :=
    List.nodup_append.mpr ⟨Finset.nodup_toList _, List.nodup_singleton v, fun a ha b hb hab => by
      subst hab; exact hMv (List.mem_singleton.mp hb ▸ ha)⟩
  have hLmem : ∀ z, z ∈ L ↔ z ∈ K := fun z => by
    simp only [L, M, List.mem_append, Finset.mem_toList, Finset.mem_erase, List.mem_singleton]
    constructor
    · rintro (⟨_, hzK⟩ | rfl)
      · exact hzK
      · exact hv
    · intro hzK
      by_cases h : z = v
      · exact Or.inr h
      · exact Or.inl ⟨h, hzK⟩
  have hLch : L.IsChain G.Adj := isChain_of_clique_list hKcl hLnd (fun z hz => (hLmem z).mp hz)
  have hLne : L ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  refine ⟨L, hLne, hLnd, hLch, hLmem, ?_⟩
  dsimp only [L]
  rw [List.getLast_append_of_ne_nil hLne (List.cons_ne_nil _ _), List.getLast_singleton]

/-- Enumerate a clique `K` starting at `u ∈ K`. -/
private lemma clique_list_start {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K : Finset α}
    (hKcl : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    {u : α} (hu : u ∈ K) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ (∀ z, z ∈ L ↔ z ∈ K) ∧ L.head hL = u := by
  let L := u :: (K.erase u).toList
  have hMu : u ∉ (K.erase u).toList := fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl
  have hLnd : L.Nodup := List.nodup_cons.mpr ⟨hMu, Finset.nodup_toList _⟩
  have hLmem : ∀ z, z ∈ L ↔ z ∈ K := fun z => by
    simp only [L, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hzK⟩)
      · exact hu
      · exact hzK
    · intro hzK
      by_cases h : z = u
      · exact Or.inl h
      · exact Or.inr ⟨h, hzK⟩
  have hLch : L.IsChain G.Adj := isChain_of_clique_list hKcl hLnd (fun z hz => (hLmem z).mp hz)
  exact ⟨L, List.cons_ne_nil _ _, hLnd, hLch, hLmem, rfl⟩

/-- Reversing a list preserves element counts. -/
private lemma count_reverse_eq {α : Type*} [DecidableEq α] (L : List α) (z : α) :
    L.reverse.count z = L.count z :=
  List.count_reverse

/-- Counting occurrences of `z` in a flattened tagged list splits over tag fibers. -/
private lemma tagged_flatten_count {α : Type*} [DecidableEq α] {r : ℕ}
    (S : List (Fin r × List α)) (z : α) :
    (S.map Prod.snd).flatten.count z =
      ∑ i : Fin r, ((S.filter (fun p => decide (p.1 = i))).map Prod.snd).flatten.count z := by
  induction S with
  | nil => simp
  | cons p t ih =>
    rcases p with ⟨k, L⟩
    simp only [List.map_cons, List.flatten_cons, List.count_append, ih]
    have hsplit : ∀ i : Fin r,
        (((k, L) :: t).filter (fun q => decide (q.1 = i)) |>.map Prod.snd).flatten.count z =
          (if k = i then L.count z else 0) +
          ((t.filter (fun q => decide (q.1 = i))).map Prod.snd).flatten.count z := by
      intro i
      by_cases hki : k = i
      · subst hki
        simp [List.count_append]
      · simp [hki]
    have hsum_eq : ∑ i : Fin r,
          (((k, L) :: t).filter (fun q => decide (q.1 = i)) |>.map Prod.snd).flatten.count z =
        (∑ i : Fin r, if k = i then L.count z else 0) +
        ∑ i : Fin r, ((t.filter (fun q => decide (q.1 = i))).map Prod.snd).flatten.count z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hsplit i)
    have hite : (∑ i : Fin r, if k = i then L.count z else 0) = L.count z := by
      rw [← Finset.add_sum_erase Finset.univ (fun i : Fin r => if k = i then L.count z else 0)
        (Finset.mem_univ k)]
      have hrest : ∑ i ∈ Finset.univ.erase k, (if k = i then L.count z else 0) = 0 :=
        Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_erase.mp hi).1.symm])
      simp [hrest]
    rw [hsum_eq, hite]

/-- From bucket `Nodup` and pairwise disjointness, a tagged interleaving has `count ≤ 1` and
exact union membership. -/
private lemma tagged_flatten_count_le_one {α : Type*} [DecidableEq α] {r : ℕ}
    (buckets : Fin r → List (List α))
    (S : List (Fin r × List α))
    (hfilt : ∀ i : Fin r, (S.filter (fun p => decide (p.1 = i))).map Prod.snd = buckets i)
    (hnd : ∀ i : Fin r, (buckets i).flatten.Nodup)
    (hdisj : ∀ i j : Fin r, i ≠ j → ∀ z, z ∈ (buckets i).flatten → z ∉ (buckets j).flatten) :
    (∀ z : α, (S.map Prod.snd).flatten.count z ≤ 1) ∧
    (∀ z : α, z ∈ (S.map Prod.snd).flatten ↔ ∃ i : Fin r, z ∈ (buckets i).flatten) := by
  have hcnt : ∀ z : α, (S.map Prod.snd).flatten.count z =
      ∑ i : Fin r, (buckets i).flatten.count z := by
    intro z
    rw [tagged_flatten_count S z]
    exact Finset.sum_congr rfl (fun i _ => by rw [hfilt i])
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [hcnt z]
    by_cases hex : ∃ i₀ : Fin r, z ∈ (buckets i₀).flatten
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsingle : ∑ i : Fin r, (buckets i).flatten.count z = (buckets i₀).flatten.count z := by
        refine Finset.sum_eq_single i₀ (fun j _ hne => ?_) (fun h => (h (Finset.mem_univ i₀)).elim)
        exact List.count_eq_zero.mpr (hdisj i₀ j hne.symm z hi₀)
      rw [hsingle]
      exact List.nodup_iff_count_le_one.mp (hnd i₀) z
    · push Not at hex
      have h0 : ∑ i : Fin r, (buckets i).flatten.count z = 0 :=
        Finset.sum_eq_zero (fun i _ => List.count_eq_zero.mpr (hex i))
      omega
  · constructor
    · intro hz
      have hpos : 0 < (S.map Prod.snd).flatten.count z := List.count_pos_iff.mpr hz
      rw [hcnt z] at hpos
      by_contra hnone
      push Not at hnone
      have h0 : ∑ i : Fin r, (buckets i).flatten.count z = 0 :=
        Finset.sum_eq_zero (fun i _ => List.count_eq_zero.mpr (hnone i))
      omega
    · rintro ⟨i₀, hi₀⟩
      have hpos : 0 < (buckets i₀).flatten.count z := List.count_pos_iff.mpr hi₀
      have hle : (buckets i₀).flatten.count z ≤ ∑ i : Fin r, (buckets i).flatten.count z :=
        Finset.single_le_sum (f := fun i : Fin r => (buckets i).flatten.count z)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      exact List.count_pos_iff.mp (by rw [hcnt z]; omega)

/-! ### Section 2: Step 1.1 — Single Nontrivial Component of `H₂` -/

/-- Length-3 (`ℓ = 2`) elimination helper for `m2_single_component`. -/
private lemma m2_single_component_len3 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x p₁ y a b c d w : α}
    (haI : a ∈ I) (hbI : b ∈ I) (hcI : c ∈ I) (hdI : d ∈ I)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hx : x ∈ s2Set G I a b) (hy : y ∈ s2Set G I c d) (hp₁ : p₁ ∈ s1Set G I w)
    (hxp : G.Adj x p₁) (hpy : G.Adj p₁ y) (hnxy : ¬G.Adj x y) (hxy_ne : x ≠ y) : False := by
  have hxI := (mem_s2Set.mp hx).1
  have hyI := (mem_s2Set.mp hy).1
  have hpI := (mem_s1Set.mp hp₁).1
  by_cases hwc : w = c ∨ w = d
  · have hkill : ∀ {c₁ c₂ : α}, c₁ ∈ I → c₂ ∈ I → c₁ ≠ c₂ →
        a ≠ c₁ → a ≠ c₂ → b ≠ c₁ → b ≠ c₂ →
        y ∈ s2Set G I c₁ c₂ → w = c₁ → False := by
      intro c₁ c₂ hc₁I hc₂I hc12 hac1 hac2 hbc1 hbc2 hy' hwc1
      have hp₁' : p₁ ∈ s1Set G I c₁ := hwc1 ▸ hp₁
      exact no_broom6_of_tree_le_five ht5
        (s2_adj_right hy').symm hpy.symm hxp.symm (s2_adj_left hx) (s2_adj_right hx)
        (fun h => s1_not_adj_I hp₁' hc₂I hc12.symm h.symm)
        (fun h => s2_not_adj_I hx hc₂I hac2.symm hbc2.symm h.symm)
        (hIind hc₂I haI hac2.symm) (hIind hc₂I hbI hbc2.symm)
        (fun h => hnxy h.symm)
        (s2_not_adj_I hy' haI hac1 hac2) (s2_not_adj_I hy' hbI hbc1 hbc2)
        (s1_not_adj_I hp₁' haI hac1) (s1_not_adj_I hp₁' hbI hbc1) (hIind haI hbI hab)
        (I_ne_S hc₂I hpI) (I_ne_S hc₂I hxI) hac2.symm hbc2.symm
        hxy_ne.symm (S_ne_I hyI haI) (S_ne_I hyI hbI)
        (S_ne_I hpI haI) (S_ne_I hpI hbI) hab
    rcases hwc with rfl | rfl
    · exact hkill hcI hdI hcd hac had hbc hbd hy rfl
    · exact hkill hdI hcI hcd.symm had hac hbd hbc (s2_comm hy) rfl
  · push Not at hwc
    obtain ⟨hwc1, hwd1⟩ := hwc
    have hkill : ∀ {a₁ : α}, a₁ ∈ I → a₁ ≠ w → a₁ ≠ c → a₁ ≠ d → G.Adj x a₁ → False := by
      intro a₁ ha₁I ha₁w ha₁c ha₁d hxa₁
      exact no_broom6_of_tree_le_five ht5
        hxa₁.symm hxp hpy (s2_adj_left hy) (s2_adj_right hy)
        (fun h => s1_not_adj_I hp₁ ha₁I ha₁w h.symm)
        (fun h => s2_not_adj_I hy ha₁I ha₁c ha₁d h.symm)
        (hIind ha₁I hcI ha₁c) (hIind ha₁I hdI ha₁d)
        hnxy
        (s2_not_adj_I hx hcI hac.symm hbc.symm) (s2_not_adj_I hx hdI had.symm hbd.symm)
        (s1_not_adj_I hp₁ hcI (Ne.symm hwc1)) (s1_not_adj_I hp₁ hdI (Ne.symm hwd1)) (hIind hcI hdI hcd)
        (I_ne_S ha₁I hpI) (I_ne_S ha₁I hyI) ha₁c ha₁d
        hxy_ne (S_ne_I hxI hcI) (S_ne_I hxI hdI)
        (S_ne_I hpI hcI) (S_ne_I hpI hdI) hcd
    by_cases hwa : w = a
    · exact hkill hbI (hwa.symm ▸ hab.symm) hbc hbd (s2_adj_right hx)
    · exact hkill haI (Ne.symm hwa) hac had (s2_adj_left hx)

/-- Length-4 (`ℓ = 3`) elimination helper for `m2_single_component`. -/
private lemma m2_single_component_len4 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x p₁ p₂ y a b c d : α}
    (haI : a ∈ I) (hbI : b ∈ I) (hcI : c ∈ I) (hdI : d ∈ I)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hx : x ∈ s2Set G I a b) (hy : y ∈ s2Set G I c d)
    (h01 : G.Adj x p₁) (h12 : G.Adj p₁ p₂) (h23 : G.Adj p₂ y)
    (hn02 : ¬G.Adj x p₂) (hn03 : ¬G.Adj x y) (hn13 : ¬G.Adj p₁ y)
    (h02ne : x ≠ p₂) (h03ne : x ≠ y) (h13ne : p₁ ≠ y)
    (hp1_s1 : p₁ ∉ I → ∃ w₁, p₁ ∈ s1Set G I w₁)
    (hp2_s1 : p₂ ∉ I → ∃ w₂, p₂ ∈ s1Set G I w₂) : False := by
  have hxI := (mem_s2Set.mp hx).1
  have hyI := (mem_s2Set.mp hy).1
  -- Reusable P₆ kill when `p₂ ∈ s1Set G I a₁` (`a₁ ∈ {a, b}`, `a₂` the other): `(a₂, x, a₁, p₂, y, c)`!
  have hkill_p2_ab : ∀ {a₁ a₂ : α}, a₁ ∈ I → a₂ ∈ I → a₁ ≠ a₂ →
      a₁ ≠ c → a₁ ≠ d → a₂ ≠ c → a₂ ≠ d →
      x ∈ s2Set G I a₁ a₂ → p₂ ∈ s1Set G I a₁ → False := by
    intro a₁ a₂ ha₁I ha₂I ha12 ha₁c ha₁d ha₂c ha₂d hx' hp2'
    have hp2I := (mem_s1Set.mp hp2').1
    exact no_P6_of_tree_le_five ht5
      (s2_adj_right hx').symm (s2_adj_left hx') (s1_adj hp2').symm h23 (s2_adj_left hy)
      (hIind ha₂I ha₁I ha12.symm)
      (fun h => s1_not_adj_I hp2' ha₂I ha12.symm h.symm)
      (fun h => s2_not_adj_I hy ha₂I ha₂c ha₂d h.symm)
      (hIind ha₂I hcI ha₂c)
      hn02 hn03 (s2_not_adj_I hx' hcI ha₁c.symm ha₂c.symm)
      (fun h => s2_not_adj_I hy ha₁I ha₁c ha₁d h.symm) (hIind ha₁I hcI ha₁c)
      (s1_not_adj_I hp2' hcI ha₁c.symm)
      ha12.symm (I_ne_S ha₂I hp2I) (I_ne_S ha₂I hyI) ha₂c
      h02ne h03ne (S_ne_I hxI hcI)
      (I_ne_S ha₁I hyI) ha₁c (S_ne_I hp2I hcI)
  -- Symmetric P₆ kill when `p₁ ∈ s1Set G I c₁` (`c₁ ∈ {c, d}`, `c₂` the other): `(a, x, p₁, c₁, y, c₂)`!
  have hkill_p1_cd : ∀ {c₁ c₂ : α}, c₁ ∈ I → c₂ ∈ I → c₁ ≠ c₂ →
      a ≠ c₁ → a ≠ c₂ → b ≠ c₁ → b ≠ c₂ →
      y ∈ s2Set G I c₁ c₂ → p₁ ∈ s1Set G I c₁ → False := by
    intro c₁ c₂ hc₁I hc₂I hc12 hac1 hac2 hbc1 hbc2 hy' hp1'
    have hp1I := (mem_s1Set.mp hp1').1
    exact no_P6_of_tree_le_five ht5
      (s2_adj_left hx).symm h01 (s1_adj hp1') (s2_adj_left hy').symm (s2_adj_right hy')
      (fun h => s1_not_adj_I hp1' haI hac1 h.symm) (hIind haI hc₁I hac1)
      (fun h => s2_not_adj_I hy' haI hac1 hac2 h.symm) (hIind haI hc₂I hac2)
      (s2_not_adj_I hx hc₁I hac1.symm hbc1.symm) hn03 (s2_not_adj_I hx hc₂I hac2.symm hbc2.symm)
      hn13 (s1_not_adj_I hp1' hc₂I hc12.symm) (hIind hc₁I hc₂I hc12)
      (I_ne_S haI hp1I) hac1 (I_ne_S haI hyI) hac2
      (S_ne_I hxI hc₁I) h03ne (S_ne_I hxI hc₂I)
      h13ne (S_ne_I hp1I hc₂I) hc12
  by_cases hp1I : p₁ ∈ I
  · have hp2I : p₂ ∉ I := fun h => hIind hp1I h h12.ne h12
    obtain ⟨w₂, hw₂⟩ := hp2_s1 hp2I
    have hp1_eq_w2 : p₁ = w₂ := by
      have hm : p₁ ∈ indepNbhd G I p₂ := mem_indepNbhd.mpr ⟨hp1I, h12.symm⟩
      rw [(mem_s1Set.mp hw₂).2, Finset.mem_singleton] at hm
      exact hm
    have hp1_in_ab : p₁ = a ∨ p₁ = b := by
      have hm : p₁ ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨hp1I, h01⟩
      rw [(mem_s2Set.mp hx).2] at hm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases hp1_in_ab with rfl | rfl
    · exact hkill_p2_ab haI hbI hab hac had hbc hbd hx (hp1_eq_w2.symm ▸ hw₂)
    · exact hkill_p2_ab hbI haI hab.symm hbc hbd hac had (s2_comm hx) (hp1_eq_w2.symm ▸ hw₂)
  · by_cases hp2I : p₂ ∈ I
    · obtain ⟨w₁, hw₁⟩ := hp1_s1 hp1I
      have hp2_eq_w1 : p₂ = w₁ := by
        have hm : p₂ ∈ indepNbhd G I p₁ := mem_indepNbhd.mpr ⟨hp2I, h12⟩
        rw [(mem_s1Set.mp hw₁).2, Finset.mem_singleton] at hm
        exact hm
      have hp2_in_cd : p₂ = c ∨ p₂ = d := by
        have hm : p₂ ∈ indepNbhd G I y := mem_indepNbhd.mpr ⟨hp2I, h23.symm⟩
        rw [(mem_s2Set.mp hy).2] at hm
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      rcases hp2_in_cd with rfl | rfl
      · exact hkill_p1_cd hcI hdI hcd hac had hbc hbd hy (hp2_eq_w1.symm ▸ hw₁)
      · exact hkill_p1_cd hdI hcI hcd.symm had hac hbd hbc (s2_comm hy) (hp2_eq_w1.symm ▸ hw₁)
    · obtain ⟨w₁, hw₁⟩ := hp1_s1 hp1I
      obtain ⟨w₂, hw₂⟩ := hp2_s1 hp2I
      by_cases hw2a : w₂ = a
      · exact hkill_p2_ab haI hbI hab hac had hbc hbd hx (hw2a ▸ hw₂)
      by_cases hw2b : w₂ = b
      · exact hkill_p2_ab hbI haI hab.symm hbc hbd hac had (s2_comm hx) (hw2b ▸ hw₂)
      by_cases hw1c : w₁ = c
      · exact hkill_p1_cd hcI hdI hcd hac had hbc hbd hy (hw1c ▸ hw₁)
      by_cases hw1d : w₁ = d
      · exact hkill_p1_cd hdI hcI hcd.symm had hac hbd hbc (s2_comm hy) (hw1d ▸ hw₁)
      -- Pick `a' ∈ {a, b} \ {w₁}` and `c' ∈ {c, d} \ {w₂}` for induced `P₆` `(a', x, p₁, p₂, y, c')`.
      have hpickA : ∃ a' ∈ I, a' ≠ w₁ ∧ a' ≠ w₂ ∧ a' ≠ c ∧ a' ≠ d ∧ G.Adj x a' := by
        by_cases h : w₁ = a
        · exact ⟨b, hbI, h.symm ▸ hab.symm, Ne.symm hw2b, hbc, hbd, s2_adj_right hx⟩
        · exact ⟨a, haI, Ne.symm h, Ne.symm hw2a, hac, had, s2_adj_left hx⟩
      have hpickC : ∃ c' ∈ I, c' ≠ w₁ ∧ c' ≠ w₂ ∧ c' ≠ a ∧ c' ≠ b ∧ G.Adj y c' := by
        by_cases h : w₂ = c
        · exact ⟨d, hdI, Ne.symm hw1d, h.symm ▸ hcd.symm, had.symm, hbd.symm, s2_adj_right hy⟩
        · exact ⟨c, hcI, Ne.symm hw1c, Ne.symm h, hac.symm, hbc.symm, s2_adj_left hy⟩
      obtain ⟨a', ha'I, ha'w1, ha'w2, ha'c, ha'd, hxa'⟩ := hpickA
      obtain ⟨c', hc'I, hc'w1, hc'w2, hc'a, hc'b, hyc'⟩ := hpickC
      have ha'c' : a' ≠ c' := by
        intro heq; subst heq
        have hm : a' ∈ indepNbhd G I y := mem_indepNbhd.mpr ⟨ha'I, hyc'⟩
        rw [(mem_s2Set.mp hy).2] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact ha'c rfl
        · exact ha'd rfl
      exact no_P6_of_tree_le_five ht5
        hxa'.symm h01 h12 h23 hyc'
        (fun h => s1_not_adj_I hw₁ ha'I ha'w1 h.symm)
        (fun h => s1_not_adj_I hw₂ ha'I ha'w2 h.symm)
        (fun h => s2_not_adj_I hy ha'I ha'c ha'd h.symm)
        (hIind ha'I hc'I ha'c')
        hn02 hn03 (s2_not_adj_I hx hc'I hc'a hc'b)
        hn13 (s1_not_adj_I hw₁ hc'I hc'w1) (s1_not_adj_I hw₂ hc'I hc'w2)
        (I_ne_S ha'I hp1I) (I_ne_S ha'I hp2I) (I_ne_S ha'I hyI) ha'c'
        h02ne h03ne (S_ne_I hxI hc'I)
        h13ne (S_ne_I hp1I hc'I) (S_ne_I hp2I hc'I)

/-- Length-5 (`ℓ = 4`) elimination helper for `m2_single_component`. -/
private lemma m2_single_component_len5 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x p₁ p₂ p₃ y a b c d : α}
    (haI : a ∈ I) (hbI : b ∈ I) (hcI : c ∈ I) (hdI : d ∈ I)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hx : x ∈ s2Set G I a b) (hy : y ∈ s2Set G I c d)
    (h01 : G.Adj x p₁) (h12 : G.Adj p₁ p₂) (h23 : G.Adj p₂ p₃) (h34 : G.Adj p₃ y)
    (hn02 : ¬G.Adj x p₂) (hn03 : ¬G.Adj x p₃) (hn04 : ¬G.Adj x y)
    (hn13 : ¬G.Adj p₁ p₃) (hn14 : ¬G.Adj p₁ y) (hn24 : ¬G.Adj p₂ y)
    (h02ne : x ≠ p₂) (h03ne : x ≠ p₃) (h04ne : x ≠ y)
    (h13ne : p₁ ≠ p₃) (h14ne : p₁ ≠ y) (h24ne : p₂ ≠ y)
    (hno_ab_p3 : ∀ u ∈ indepNbhd G I x, ¬G.Adj u p₃)
    (hno_cd_p1 : ∀ v ∈ indepNbhd G I y, ¬G.Adj p₁ v)
    (hp1_s1 : p₁ ∉ I → ∃ w₁, p₁ ∈ s1Set G I w₁)
    (hp2_s1 : p₂ ∉ I → ∃ w₂, p₂ ∈ s1Set G I w₂)
    (hp3_s1 : p₃ ∉ I → ∃ w₃, p₃ ∈ s1Set G I w₃) : False := by
  have hxI := (mem_s2Set.mp hx).1
  have hyI := (mem_s2Set.mp hy).1
  have hnot_both_p2 : (∀ u ∈ indepNbhd G I x, ¬G.Adj u p₂) ∨ (∀ v ∈ indepNbhd G I y, ¬G.Adj p₂ v) := by
    by_cases hp2I : p₂ ∈ I
    · left
      intro u hu hup2
      exact hIind (mem_indepNbhd.mp hu).1 hp2I hup2.ne hup2
    · obtain ⟨w₂, hw₂⟩ := hp2_s1 hp2I
      by_cases hw2_ab : w₂ = a ∨ w₂ = b
      · right
        intro v hv hp2v
        have hvI := (mem_indepNbhd.mp hv).1
        have hvc : v = c ∨ v = d := by
          rw [(mem_s2Set.mp hy).2] at hv
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
        have hvw2 : v ≠ w₂ := by
          rcases hw2_ab with rfl | rfl <;> rcases hvc with rfl | rfl
          · exact hac.symm
          · exact had.symm
          · exact hbc.symm
          · exact hbd.symm
        exact s1_not_adj_I hw₂ hvI hvw2 hp2v
      · push Not at hw2_ab
        left
        intro u hu hup2
        have huI := (mem_indepNbhd.mp hu).1
        have hua : u = a ∨ u = b := by
          rw [(mem_s2Set.mp hx).2] at hu
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        have huw2 : u ≠ w₂ := by
          rcases hua with rfl | rfl
          · exact Ne.symm hw2_ab.1
          · exact Ne.symm hw2_ab.2
        exact s1_not_adj_I hw₂ huI huw2 hup2.symm
  rcases hnot_both_p2 with hno_ab_p2 | hno_cd_p2
  · have hex_a : ∃ a' ∈ indepNbhd G I x, a' ≠ p₁ ∧ ¬G.Adj a' p₁ := by
      by_cases hp1I : p₁ ∈ I
      · by_cases ha1 : a = p₁
        · exact ⟨b, (mem_s2Set.mp hx).2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
            ha1 ▸ hab.symm, hIind hbI hp1I (ha1 ▸ hab.symm)⟩
        · exact ⟨a, (mem_s2Set.mp hx).2.symm ▸ Finset.mem_insert_self a {b}, ha1, hIind haI hp1I ha1⟩
      · obtain ⟨w₁, hw₁⟩ := hp1_s1 hp1I
        by_cases ha1 : a = w₁
        · exact ⟨b, (mem_s2Set.mp hx).2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
            fun h => hp1I (h ▸ hbI), fun hadj => s1_not_adj_I hw₁ hbI (ha1 ▸ hab.symm) hadj.symm⟩
        · exact ⟨a, (mem_s2Set.mp hx).2.symm ▸ Finset.mem_insert_self a {b},
            fun h => hp1I (h ▸ haI), fun hadj => s1_not_adj_I hw₁ haI ha1 hadj.symm⟩
    obtain ⟨a', ha'M, ha'p1_ne, hna'p1⟩ := hex_a
    have ha'I := (mem_indepNbhd.mp ha'M).1
    have hxa' := (mem_indepNbhd.mp ha'M).2
    have ha'_cd : a' ≠ c ∧ a' ≠ d := by
      rw [(mem_s2Set.mp hx).2] at ha'M
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'M
      rcases ha'M with rfl | rfl
      · exact ⟨hac, had⟩
      · exact ⟨hbc, hbd⟩
    exact no_P6_of_tree_le_five ht5 hxa'.symm h01 h12 h23 h34
      hna'p1 (hno_ab_p2 a' ha'M) (hno_ab_p3 a' ha'M)
      (fun h => s2_not_adj_I hy ha'I ha'_cd.1 ha'_cd.2 h.symm)
      hn02 hn03 hn04 hn13 hn14 hn24
      ha'p1_ne (fun h => hn02 (h ▸ hxa')) (fun h => hn03 (h ▸ hxa')) (fun h => hyI (h ▸ ha'I))
      h02ne h03ne h04ne h13ne h14ne h24ne
  · have hex_c : ∃ c' ∈ indepNbhd G I y, c' ≠ p₃ ∧ ¬G.Adj p₃ c' := by
      by_cases hp3I : p₃ ∈ I
      · by_cases hc3 : c = p₃
        · exact ⟨d, (mem_s2Set.mp hy).2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d),
            hc3 ▸ hcd.symm, hIind hp3I hdI (hc3 ▸ hcd)⟩
        · exact ⟨c, (mem_s2Set.mp hy).2.symm ▸ Finset.mem_insert_self c {d}, hc3, hIind hp3I hcI (Ne.symm hc3)⟩
      · obtain ⟨w₃, hw₃⟩ := hp3_s1 hp3I
        by_cases hc3 : c = w₃
        · exact ⟨d, (mem_s2Set.mp hy).2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d),
            fun h => hp3I (h ▸ hdI), fun hadj => s1_not_adj_I hw₃ hdI (hc3 ▸ hcd.symm) hadj⟩
        · exact ⟨c, (mem_s2Set.mp hy).2.symm ▸ Finset.mem_insert_self c {d},
            fun h => hp3I (h ▸ hcI), fun hadj => s1_not_adj_I hw₃ hcI hc3 hadj⟩
    obtain ⟨c', hc'M, hc'p3_ne, hnp3c'⟩ := hex_c
    have hc'I := (mem_indepNbhd.mp hc'M).1
    have hyc' := (mem_indepNbhd.mp hc'M).2
    have hc'_ab : c' ≠ a ∧ c' ≠ b := by
      rw [(mem_s2Set.mp hy).2] at hc'M
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'M
      rcases hc'M with rfl | rfl
      · exact ⟨hac.symm, hbc.symm⟩
      · exact ⟨had.symm, hbd.symm⟩
    exact no_P6_of_tree_le_five ht5 h01 h12 h23 h34 hyc'
      hn02 hn03 hn04 (s2_not_adj_I hx hc'I hc'_ab.1 hc'_ab.2)
      hn13 hn14 (hno_cd_p1 c' hc'M) hn24 (hno_cd_p2 c' hc'M) hnp3c'
      h02ne h03ne h04ne (S_ne_I hxI hc'I)
      h13ne h14ne (fun h => hn14 (h.symm ▸ hyc'.symm))
      h24ne (fun h => hn24 (h.symm ▸ hyc'.symm)) hc'p3_ne.symm

/-- **Lemma M1.1 (Step 1.1)**: All edges of `H₂` lie in a single connected component of `H₂`. -/
private lemma m2_single_component {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hconn : G.Connected) (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {a₀ b₀ c₀ d₀ : α} (he₁ : (h2Graph G I).Adj a₀ b₀) (he₂ : (h2Graph G I).Adj c₀ d₀) :
    (h2Graph G I).Reachable a₀ c₀ := by
  classical
  by_contra hnot
  let C₁ : Finset α := I.filter (fun v => (h2Graph G I).Reachable a₀ v)
  let Start (v : α) : Prop := v ∉ I ∧ (indepNbhd G I v).card = 2 ∧ indepNbhd G I v ⊆ C₁
  let Goal (v : α) : Prop := v ∉ I ∧ (indepNbhd G I v).card = 2 ∧ Disjoint (indepNbhd G I v) C₁
  have hS2_dichot : ∀ v : α, v ∉ I → (indepNbhd G I v).card = 2 → Start v ∨ Goal v := by
    intro v hvI hv2
    obtain ⟨u, w, huw, hMeq⟩ := exists_pair_of_card_eq_two hv2
    have huI : u ∈ I := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_self u {w})).1
    have hwI : w ∈ I := (mem_indepNbhd.mp (hMeq.symm ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).1
    have hadj : (h2Graph G I).Adj u w := ⟨huI, hwI, huw, v, hvI, hMeq⟩
    by_cases huC : u ∈ C₁
    · left
      have hru : (h2Graph G I).Reachable a₀ u := (Finset.mem_filter.mp huC).2
      have hwC : w ∈ C₁ := Finset.mem_filter.mpr ⟨hwI, hru.trans hadj.reachable⟩
      refine ⟨hvI, hv2, fun z hz => ?_⟩
      rw [hMeq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · right
      have hwC : w ∉ C₁ := fun hw => huC (Finset.mem_filter.mpr
        ⟨huI, (Finset.mem_filter.mp hw).2.trans hadj.symm.reachable⟩)
      refine ⟨hvI, hv2, Finset.disjoint_left.mpr fun z hz hzC => ?_⟩
      rw [hMeq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact huC hzC
      · exact hwC hzC
  obtain ⟨ha₀I, hb₀I, hab₀, x₀, hx₀I, hx₀M⟩ := he₁
  obtain ⟨hc₀I, hd₀I, hcd₀, y₀, hy₀I, hy₀M⟩ := he₂
  have hx₀S : Start x₀ := by
    rcases hS2_dichot x₀ hx₀I (by rw [hx₀M, Finset.card_pair hab₀]) with hS | hG
    · exact hS
    · exfalso
      have ha₀C : a₀ ∈ C₁ := Finset.mem_filter.mpr ⟨ha₀I, SimpleGraph.Reachable.refl a₀⟩
      exact Finset.disjoint_left.mp hG.2.2 (hx₀M.symm ▸ Finset.mem_insert_self a₀ {b₀}) ha₀C
  have hy₀G : Goal y₀ := by
    rcases hS2_dichot y₀ hy₀I (by rw [hy₀M, Finset.card_pair hcd₀]) with hS | hG
    · exfalso
      have hc₀C : c₀ ∈ C₁ := hS.2.2 (hy₀M.symm ▸ Finset.mem_insert_self c₀ {d₀})
      exact hnot (Finset.mem_filter.mp hc₀C).2
    · exact hG
  obtain ⟨wk⟩ := hconn x₀ y₀
  have hEx : ∃ (P : List α) (hP : P ≠ []), P.IsChain G.Adj ∧ Start (P.head hP) ∧ Goal (P.getLast hP) :=
    ⟨wk.support, wk.support_ne_nil, wk.isChain_adj_support,
      by rw [Walk.head_support]; exact hx₀S, by rw [Walk.getLast_support]; exact hy₀G⟩
  obtain ⟨P, hP, hPnd, hPch, hPh, hPl, hnoS, hnoG, hchord, hminP⟩ :=
    exists_min_chain_rel G.Adj Start Goal hEx
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP
  have hP0S : Start (P[0]'hPpos) := by simpa [List.head_eq_getElem_zero hP] using hPh
  have hPlG : Goal (P[P.length - 1]'(by omega)) := by simpa [List.getLast_eq_getElem hP] using hPl
  have hdisj0l : Disjoint (indepNbhd G I (P[0]'hPpos)) (indepNbhd G I (P[P.length - 1]'(by omega))) :=
    Finset.disjoint_of_subset_left hP0S.2.2 hPlG.2.2.symm
  have hPlen2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by omega
    have h0eq : P[0]'hPpos = P[P.length - 1]'(by omega) := by congr 1; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hP0S.2.1]; omega : 0 < (indepNbhd G I (P[0]'hPpos)).card)
    exact Finset.disjoint_left.mp hdisj0l hu (h0eq ▸ hu)
  have hStep : ∀ (i : ℕ) (hi : i + 1 < P.length), G.Adj P[i] P[i + 1] :=
    fun i hi => List.isChain_iff_getElem.mp hPch i hi
  have hP_inj : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i ≠ j → P[i] ≠ P[j] :=
    fun i j hi hj hij heq => hij ((List.Nodup.getElem_inj_iff hPnd).mp heq)
  -- Every interior vertex outside `I` must lie in `S₁`!
  have hint_s1 : ∀ (i : ℕ) (hi : i < P.length), 0 < i → i + 1 < P.length → P[i] ∉ I →
      ∃ w, P[i] ∈ s1Set G I w := by
    intro i hi hi0 hilt hni
    have h1 := (indepNbhd_card_bounds ht5 hIind hImax hni).1
    have h2 := hle2 P[i] hni
    have hne2 : (indepNbhd G I P[i]).card ≠ 2 := by
      intro h2eq
      rcases hS2_dichot P[i] hni h2eq with hS | hG
      · exact hnoS i hi hi0 hS
      · exact hnoG i hi hilt hG
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by omega : (indepNbhd G I P[i]).card = 1)
    exact ⟨w, mem_s1Set.mpr ⟨hni, hw⟩⟩
  obtain ⟨a, b, hab, hM0⟩ := exists_pair_of_card_eq_two hP0S.2.1
  obtain ⟨c, d, hcd, hMl⟩ := exists_pair_of_card_eq_two hPlG.2.1
  have haI : a ∈ I := (mem_indepNbhd.mp (hM0.symm ▸ Finset.mem_insert_self a {b})).1
  have hbI : b ∈ I := (mem_indepNbhd.mp (hM0.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
  have hcI : c ∈ I := (mem_indepNbhd.mp (hMl.symm ▸ Finset.mem_insert_self c {d})).1
  have hdI : d ∈ I := (mem_indepNbhd.mp (hMl.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).1
  have hac : a ≠ c := fun h => by
    subst h
    exact Finset.disjoint_left.mp hdisj0l
      (hM0.symm ▸ Finset.mem_insert_self a {b}) (hMl.symm ▸ Finset.mem_insert_self a {d})
  have had : a ≠ d := fun h => by
    subst h
    exact Finset.disjoint_left.mp hdisj0l
      (hM0.symm ▸ Finset.mem_insert_self a {b})
      (hMl.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
  have hbc : b ≠ c := fun h => by
    subst h
    exact Finset.disjoint_left.mp hdisj0l
      (hM0.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (hMl.symm ▸ Finset.mem_insert_self b {d})
  have hbd : b ≠ d := fun h => by
    subst h
    exact Finset.disjoint_left.mp hdisj0l
      (hM0.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (hMl.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hx_s2 : P[0]'hPpos ∈ s2Set G I a b := mem_s2Set.mpr ⟨hP0S.1, hM0⟩
  have hy_s2 : P[P.length - 1]'(by omega) ∈ s2Set G I c d := mem_s2Set.mpr ⟨hPlG.1, hMl⟩
  by_cases hlen6 : 6 ≤ P.length
  · exact no_P6_of_tree_le_five ht5 (hStep 0 (by omega)) (hStep 1 (by omega)) (hStep 2 (by omega))
      (hStep 3 (by omega)) (hStep 4 (by omega))
      (hchord 0 2 (by omega) (by omega) (by omega)) (hchord 0 3 (by omega) (by omega) (by omega))
      (hchord 0 4 (by omega) (by omega) (by omega)) (hchord 0 5 (by omega) (by omega) (by omega))
      (hchord 1 3 (by omega) (by omega) (by omega)) (hchord 1 4 (by omega) (by omega) (by omega))
      (hchord 1 5 (by omega) (by omega) (by omega))
      (hchord 2 4 (by omega) (by omega) (by omega)) (hchord 2 5 (by omega) (by omega) (by omega))
      (hchord 3 5 (by omega) (by omega) (by omega))
      (hP_inj 0 2 (by omega) (by omega) (by omega)) (hP_inj 0 3 (by omega) (by omega) (by omega))
      (hP_inj 0 4 (by omega) (by omega) (by omega)) (hP_inj 0 5 (by omega) (by omega) (by omega))
      (hP_inj 1 3 (by omega) (by omega) (by omega)) (hP_inj 1 4 (by omega) (by omega) (by omega))
      (hP_inj 1 5 (by omega) (by omega) (by omega))
      (hP_inj 2 4 (by omega) (by omega) (by omega)) (hP_inj 2 5 (by omega) (by omega) (by omega))
      (hP_inj 3 5 (by omega) (by omega) (by omega))
  · by_cases hlen2 : P.length = 2
    · have h1eq : P[1]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
      exact s2_disj_not_adj ht5 hIind hP0S.1 hPlG.1 hP0S.2.1 hPlG.2.1 hdisj0l
        (h1eq ▸ hStep 0 (by omega))
    · by_cases hlen3 : P.length = 3
      · have h2eq : P[2]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
        have hp1I : P[1]'(by omega) ∉ I := fun hI => Finset.disjoint_left.mp hdisj0l
          (mem_indepNbhd.mpr ⟨hI, hStep 0 (by omega)⟩)
          (mem_indepNbhd.mpr ⟨hI, (h2eq ▸ hStep 1 (by omega)).symm⟩)
        obtain ⟨w, hw⟩ := hint_s1 1 (by omega) (by omega) (by omega) hp1I
        exact m2_single_component_len3 ht5 hIind haI hbI hcI hdI hab hcd hac had hbc hbd
          hx_s2 (h2eq.symm ▸ hy_s2) hw (hStep 0 (by omega)) (hStep 1 (by omega))
          (hchord 0 2 (by omega) (by omega) (by omega)) (hP_inj 0 2 (by omega) (by omega) (by omega))
      · by_cases hlen4 : P.length = 4
        · have h3eq : P[3]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
          exact m2_single_component_len4 ht5 hIind haI hbI hcI hdI hab hcd hac had hbc hbd
            hx_s2 (h3eq.symm ▸ hy_s2)
            (hStep 0 (by omega)) (hStep 1 (by omega)) (hStep 2 (by omega))
            (hchord 0 2 (by omega) (by omega) (by omega))
            (hchord 0 3 (by omega) (by omega) (by omega))
            (hchord 1 3 (by omega) (by omega) (by omega))
            (hP_inj 0 2 (by omega) (by omega) (by omega))
            (hP_inj 0 3 (by omega) (by omega) (by omega))
            (hP_inj 1 3 (by omega) (by omega) (by omega))
            (hint_s1 1 (by omega) (by omega) (by omega))
            (hint_s1 2 (by omega) (by omega) (by omega))
        · have hlen5 : P.length = 5 := by omega
          have h4eq : P[4]'(by omega) = P[P.length - 1]'(by omega) := by congr 1; omega
          have hno_ab_p3 : ∀ u ∈ indepNbhd G I (P[0]'hPpos), ¬G.Adj u (P[3]'(by omega)) := by
            intro u hu hup3
            have hQ : ([P[0]'hPpos, u, P[3]'(by omega), P[4]'(by omega)] : List α).IsChain G.Adj :=
              List.isChain_cons_cons.mpr ⟨(mem_indepNbhd.mp hu).2,
                List.isChain_cons_cons.mpr ⟨hup3,
                  List.isChain_cons_cons.mpr ⟨hStep 3 (by omega), List.isChain_singleton _⟩⟩⟩
            have hle := hminP [P[0]'hPpos, u, P[3]'(by omega), P[4]'(by omega)]
              (List.cons_ne_nil _ _) hQ hP0S (by simpa [h4eq] using hPlG)
            simp at hle
            omega
          have hno_cd_p1 : ∀ v ∈ indepNbhd G I (P[4]'(by omega)), ¬G.Adj (P[1]'(by omega)) v := by
            intro v hv hp1v
            have hQ : ([P[0]'hPpos, P[1]'(by omega), v, P[4]'(by omega)] : List α).IsChain G.Adj :=
              List.isChain_cons_cons.mpr ⟨hStep 0 (by omega),
                List.isChain_cons_cons.mpr ⟨hp1v,
                  List.isChain_cons_cons.mpr ⟨(mem_indepNbhd.mp hv).2.symm, List.isChain_singleton _⟩⟩⟩
            have hle := hminP [P[0]'hPpos, P[1]'(by omega), v, P[4]'(by omega)]
              (List.cons_ne_nil _ _) hQ hP0S (by simpa [h4eq] using hPlG)
            simp at hle
            omega
          exact m2_single_component_len5 ht5 hIind haI hbI hcI hdI hab hcd hac had hbc hbd
            hx_s2 (h4eq.symm ▸ hy_s2)
            (hStep 0 (by omega)) (hStep 1 (by omega)) (hStep 2 (by omega)) (hStep 3 (by omega))
            (hchord 0 2 (by omega) (by omega) (by omega))
            (hchord 0 3 (by omega) (by omega) (by omega))
            (hchord 0 4 (by omega) (by omega) (by omega))
            (hchord 1 3 (by omega) (by omega) (by omega))
            (hchord 1 4 (by omega) (by omega) (by omega))
            (hchord 2 4 (by omega) (by omega) (by omega))
            (hP_inj 0 2 (by omega) (by omega) (by omega))
            (hP_inj 0 3 (by omega) (by omega) (by omega))
            (hP_inj 0 4 (by omega) (by omega) (by omega))
            (hP_inj 1 3 (by omega) (by omega) (by omega))
            (hP_inj 1 4 (by omega) (by omega) (by omega))
            (hP_inj 2 4 (by omega) (by omega) (by omega))
            hno_ab_p3 hno_cd_p1
            (hint_s1 1 (by omega) (by omega) (by omega))
            (hint_s1 2 (by omega) (by omega) (by omega))
            (hint_s1 3 (by omega) (by omega) (by omega))

/-! ### Section 3: Step 1.2 — Lemma M1.2 (Forbidden Subgraphs & `I_out = ∅` from a `P₄`) -/

/-- Left half of forced edges on a `P₄ = (v₀, v₁, v₂, v₃)` in `H₂`: `x₁ ≁ x₂` and `x₁ ~ m`. -/
private lemma m2_p4_forced_edge_left {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {v₀ v₁ v₂ v₃ x₁ m x₂ : α}
    (hv₀I : v₀ ∈ I) (hv₁I : v₁ ∈ I) (hv₂I : v₂ ∈ I) (hv₃I : v₃ ∈ I)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hx₁ : x₁ ∈ s2Set G I v₀ v₁) (hm : m ∈ s2Set G I v₁ v₂) (hx₂ : x₂ ∈ s2Set G I v₂ v₃) :
    ¬G.Adj x₁ x₂ ∧ G.Adj x₁ m := by
  have hx₁I := (mem_s2Set.mp hx₁).1
  have hmI := (mem_s2Set.mp hm).1
  have hx₂I := (mem_s2Set.mp hx₂).1
  have hnx12 : ¬G.Adj x₁ x₂ :=
    s2Set_disj_not_adj ht5 hIind h01 h23 h02 h03 h12 h13 hx₁ hx₂
  have hx1m_ne : x₁ ≠ m := s2_ne_s2_of_not_mem hx₁ hm h01 h02
  have hx12_ne : x₁ ≠ x₂ := s2_ne_s2_of_not_mem hx₁ hx₂ h02 h03
  have hmx2_ne : m ≠ x₂ := s2_ne_s2_of_not_mem hm hx₂ h12 h13
  refine ⟨hnx12, ?_⟩
  by_contra hnx1m
  by_cases hmx2 : G.Adj m x₂
  · exact no_P6_of_tree_le_five ht5
      (s2_adj_left hx₁).symm (s2_adj_right hx₁) (s2_adj_left hm).symm hmx2 (s2_adj_right hx₂)
      (hIind hv₀I hv₁I h01)
      (fun h => s2_not_adj_I hm hv₀I h01 h02 h.symm)
      (fun h => s2_not_adj_I hx₂ hv₀I h02 h03 h.symm)
      (hIind hv₀I hv₃I h03)
      hnx1m hnx12 (s2_not_adj_I hx₁ hv₃I h03.symm h13.symm)
      (fun h => s2_not_adj_I hx₂ hv₁I h12 h13 h.symm) (hIind hv₁I hv₃I h13)
      (s2_not_adj_I hm hv₃I h13.symm h23.symm)
      h01 (I_ne_S hv₀I hmI) (I_ne_S hv₀I hx₂I) h03
      hx1m_ne hx12_ne (S_ne_I hx₁I hv₃I)
      (I_ne_S hv₁I hx₂I) h13 (S_ne_I hmI hv₃I)
  · exact no_P6_of_tree_le_five ht5
      (s2_adj_left hx₁).symm (s2_adj_right hx₁) (s2_adj_left hm).symm (s2_adj_right hm) (s2_adj_left hx₂).symm
      (hIind hv₀I hv₁I h01)
      (fun h => s2_not_adj_I hm hv₀I h01 h02 h.symm)
      (hIind hv₀I hv₂I h02)
      (fun h => s2_not_adj_I hx₂ hv₀I h02 h03 h.symm)
      hnx1m (s2_not_adj_I hx₁ hv₂I h02.symm h12.symm) hnx12
      (hIind hv₁I hv₂I h12) (fun h => s2_not_adj_I hx₂ hv₁I h12 h13 h.symm) hmx2
      h01 (I_ne_S hv₀I hmI) h02 (I_ne_S hv₀I hx₂I)
      hx1m_ne (S_ne_I hx₁I hv₂I) hx12_ne
      h12 (I_ne_S hv₁I hx₂I) hmx2_ne

/-- **Lemma M1.2 (1) — Forced edges on any `P₄` in `H₂`**:
`x₁ ≁ x₂`, `x₁ ~ m`, and `m ~ x₂`. -/
private lemma m2_p4_forced_edges {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {v₀ v₁ v₂ v₃ x₁ m x₂ : α}
    (hv₀I : v₀ ∈ I) (hv₁I : v₁ ∈ I) (hv₂I : v₂ ∈ I) (hv₃I : v₃ ∈ I)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hx₁ : x₁ ∈ s2Set G I v₀ v₁) (hm : m ∈ s2Set G I v₁ v₂) (hx₂ : x₂ ∈ s2Set G I v₂ v₃) :
    ¬G.Adj x₁ x₂ ∧ G.Adj x₁ m ∧ G.Adj m x₂ := by
  have hL := m2_p4_forced_edge_left ht5 hIind hv₀I hv₁I hv₂I hv₃I h01 h02 h03 h12 h13 h23 hx₁ hm hx₂
  have hR := m2_p4_forced_edge_left ht5 hIind hv₃I hv₂I hv₁I hv₀I h23.symm h13.symm h03.symm
    h12.symm h02.symm h01.symm (s2_comm hx₂) (s2_comm hm) (s2_comm hx₁)
  exact ⟨hL.1, hL.2, hR.2.symm⟩

/-- **Lemma M1.2 (2) — No `P₅` in `H₂`** (not even non-induced). -/
private lemma m2_no_P5 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {v₀ v₁ v₂ v₃ v₄ : α}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (e01 : (h2Graph G I).Adj v₀ v₁) (e12 : (h2Graph G I).Adj v₁ v₂)
    (e23 : (h2Graph G I).Adj v₂ v₃) (e34 : (h2Graph G I).Adj v₃ v₄) : False := by
  obtain ⟨hv₀I, hv₁I, _, x₁, hx₁I, hx₁M⟩ := e01
  obtain ⟨_, hv₂I, _, x₂, hx₂I, hx₂M⟩ := e12
  obtain ⟨_, hv₃I, _, x₃, hx₃I, hx₃M⟩ := e23
  obtain ⟨_, hv₄I, _, x₄, hx₄I, hx₄M⟩ := e34
  have hx₁ : x₁ ∈ s2Set G I v₀ v₁ := mem_s2Set.mpr ⟨hx₁I, hx₁M⟩
  have hx₂ : x₂ ∈ s2Set G I v₁ v₂ := mem_s2Set.mpr ⟨hx₂I, hx₂M⟩
  have hx₃ : x₃ ∈ s2Set G I v₂ v₃ := mem_s2Set.mpr ⟨hx₃I, hx₃M⟩
  have hx₄ : x₄ ∈ s2Set G I v₃ v₄ := mem_s2Set.mpr ⟨hx₄I, hx₄M⟩
  have hL := m2_p4_forced_edges ht5 hIind hv₀I hv₁I hv₂I hv₃I h01 h02 h03 h12 h13 h23 hx₁ hx₂ hx₃
  have hR := m2_p4_forced_edges ht5 hIind hv₁I hv₂I hv₃I hv₄I h12 h13 h14 h23 h24 h34 hx₂ hx₃ hx₄
  have hnx14 : ¬G.Adj x₁ x₄ :=
    s2Set_disj_not_adj ht5 hIind h01 h34 h03 h04 h13 h14 hx₁ hx₄
  exact no_P6_of_tree_le_five ht5
    (s2_adj_left hx₁).symm hL.2.1 hL.2.2 hR.2.2 (s2_adj_right hx₄)
    (fun h => s2_not_adj_I hx₂ hv₀I h01 h02 h.symm)
    (fun h => s2_not_adj_I hx₃ hv₀I h02 h03 h.symm)
    (fun h => s2_not_adj_I hx₄ hv₀I h03 h04 h.symm)
    (hIind hv₀I hv₄I h04)
    hL.1 hnx14 (s2_not_adj_I hx₁ hv₄I h04.symm h14.symm)
    hR.1 (s2_not_adj_I hx₂ hv₄I h14.symm h24.symm)
    (s2_not_adj_I hx₃ hv₄I h24.symm h34.symm)
    (I_ne_S hv₀I hx₂I) (I_ne_S hv₀I hx₃I) (I_ne_S hv₀I hx₄I) h04
    (s2_ne_s2_of_not_mem hx₁ hx₃ h02 h03) (s2_ne_s2_of_not_mem hx₁ hx₄ h03 h04) (S_ne_I hx₁I hv₄I)
    (s2_ne_s2_of_not_mem hx₂ hx₄ h13 h14) (S_ne_I hx₂I hv₄I) (S_ne_I hx₃I hv₄I)

/-- If `H₂` contains a `P₄ = (v₀, v₁, v₂, v₃)`, then every vertex `a` incident to an `H₂`-edge
either lies in `{v₀, v₁, v₂, v₃}` or is directly `H₂`-adjacent to `v₁` or `v₂`. -/
private lemma m2_p4_vertex_attach {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hconn : G.Connected) (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {v₀ v₁ v₂ v₃ : α}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (e01 : (h2Graph G I).Adj v₀ v₁) (e12 : (h2Graph G I).Adj v₁ v₂) (e23 : (h2Graph G I).Adj v₂ v₃)
    {a : α} (ha_deg : ∃ b, (h2Graph G I).Adj a b) :
    a ∈ ({v₀, v₁, v₂, v₃} : Finset α) ∨
      (a ∉ ({v₀, v₁, v₂, v₃} : Finset α) ∧
        ((h2Graph G I).Adj a v₁ ∨ (h2Graph G I).Adj a v₂)) := by
  classical
  let P4 : Finset α := {v₀, v₁, v₂, v₃}
  by_cases haP4 : a ∈ P4
  · exact Or.inl haP4
  · right
    refine ⟨haP4, ?_⟩
    obtain ⟨b, hab⟩ := ha_deg
    have hreach : (h2Graph G I).Reachable a v₀ :=
      m2_single_component hconn ht5 hIind hImax hle2 hab e01
    obtain ⟨wk⟩ := hreach
    have hEx : ∃ (Q : List α) (hQ : Q ≠ []),
        Q.IsChain (h2Graph G I).Adj ∧ Q.head hQ = a ∧ Q.getLast hQ ∈ P4 :=
      ⟨wk.support, wk.support_ne_nil, wk.isChain_adj_support,
        by rw [Walk.head_support], by rw [Walk.getLast_support]; simp [P4]⟩
    obtain ⟨Q, hQ, hQnd, hQch, hQh, hQl, _, hnoG, _, _⟩ :=
      exists_min_chain_rel (h2Graph G I).Adj (· = a) (· ∈ P4) hEx
    have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQ
    have hQ0 : Q[0]'hQpos = a := by simpa [List.head_eq_getElem_zero hQ] using hQh
    have hQl_mem : Q[Q.length - 1]'(by omega) ∈ P4 := by simpa [List.getLast_eq_getElem hQ] using hQl
    have hQ2 : 2 ≤ Q.length := by
      by_contra hlt
      have h1 : Q.length = 1 := by omega
      have : Q[0]'hQpos = Q[Q.length - 1]'(by omega) := by congr 1; omega
      exact haP4 (hQ0 ▸ this.symm ▸ hQl_mem)
    have hStep : ∀ (i : ℕ) (hi : i + 1 < Q.length), (h2Graph G I).Adj Q[i] Q[i + 1] :=
      fun i hi => List.isChain_iff_getElem.mp hQch i hi
    by_cases hQlen2 : Q.length = 2
    · have h1eq : Q[1]'(by omega) = Q[Q.length - 1]'(by omega) := by congr 1; omega
      have ha_adj : (h2Graph G I).Adj a (Q[1]'(by omega)) := hQ0 ▸ hStep 0 (by omega)
      have h1P4 : Q[1]'(by omega) ∈ P4 := h1eq.symm ▸ hQl_mem
      have ha0 : a ≠ v₀ := fun h => haP4 (by simp [P4, h])
      have ha1 : a ≠ v₁ := fun h => haP4 (by simp [P4, h])
      have ha2 : a ≠ v₂ := fun h => haP4 (by simp [P4, h])
      have ha3 : a ≠ v₃ := fun h => haP4 (by simp [P4, h])
      simp only [P4, Finset.mem_insert, Finset.mem_singleton] at h1P4
      rcases h1P4 with h1 | h1 | h1 | h1
      · exact (m2_no_P5 ht5 hIind ha0 ha1 ha2 ha3 h01 h02 h03 h12 h13 h23 (h1 ▸ ha_adj) e01 e12 e23).elim
      · exact Or.inl (h1 ▸ ha_adj)
      · exact Or.inr (h1 ▸ ha_adj)
      · exact (m2_no_P5 ht5 hIind h01 h02 h03 ha0.symm h12 h13 ha1.symm h23 ha2.symm ha3.symm
          e01 e12 e23 (h1 ▸ ha_adj).symm).elim
    · exfalso
      have hQ3 : 3 ≤ Q.length := by omega
      let q₁ := Q[Q.length - 3]'(by omega)
      let q₂ := Q[Q.length - 2]'(by omega)
      let q₃ := Q[Q.length - 1]'(by omega)
      have hq1_not : q₁ ∉ P4 := hnoG (Q.length - 3) (by omega) (by omega)
      have hq2_not : q₂ ∉ P4 := hnoG (Q.length - 2) (by omega) (by omega)
      have hq12_ne : q₁ ≠ q₂ := fun heq => by
        have := (List.Nodup.getElem_inj_iff hQnd).mp heq
        omega
      have hq12 : (h2Graph G I).Adj q₁ q₂ := by
        have := hStep (Q.length - 3) (by omega)
        simpa only [show Q.length - 3 + 1 = Q.length - 2 by omega] using this
      have hq23 : (h2Graph G I).Adj q₂ q₃ := by
        have := hStep (Q.length - 2) (by omega)
        simpa only [show Q.length - 2 + 1 = Q.length - 1 by omega] using this
      have hne1 : ∀ v ∈ P4, q₁ ≠ v := fun v hv heq => hq1_not (heq.symm ▸ hv)
      have hne2 : ∀ v ∈ P4, q₂ ≠ v := fun v hv heq => hq2_not (heq.symm ▸ hv)
      have hq3P4 : q₃ ∈ P4 := hQl_mem
      simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hq3P4
      rcases hq3P4 with h3 | h3 | h3 | h3
      · exact m2_no_P5 ht5 hIind hq12_ne
          (hne1 v₀ (by simp [P4])) (hne1 v₁ (by simp [P4])) (hne1 v₂ (by simp [P4]))
          (hne2 v₀ (by simp [P4])) (hne2 v₁ (by simp [P4])) (hne2 v₂ (by simp [P4]))
          h01 h02 h12 hq12 (h3 ▸ hq23) e01 e12
      · exact m2_no_P5 ht5 hIind hq12_ne
          (hne1 v₁ (by simp [P4])) (hne1 v₂ (by simp [P4])) (hne1 v₃ (by simp [P4]))
          (hne2 v₁ (by simp [P4])) (hne2 v₂ (by simp [P4])) (hne2 v₃ (by simp [P4]))
          h12 h13 h23 hq12 (h3 ▸ hq23) e12 e23
      · exact m2_no_P5 ht5 hIind hq12_ne
          (hne1 v₂ (by simp [P4])) (hne1 v₁ (by simp [P4])) (hne1 v₀ (by simp [P4]))
          (hne2 v₂ (by simp [P4])) (hne2 v₁ (by simp [P4])) (hne2 v₀ (by simp [P4]))
          h12.symm h02.symm h01.symm hq12 (h3 ▸ hq23) e12.symm e01.symm
      · exact m2_no_P5 ht5 hIind hq12_ne
          (hne1 v₃ (by simp [P4])) (hne1 v₂ (by simp [P4])) (hne1 v₁ (by simp [P4]))
          (hne2 v₃ (by simp [P4])) (hne2 v₂ (by simp [P4])) (hne2 v₁ (by simp [P4]))
          h23.symm h13.symm h12.symm hq12 (h3 ▸ hq23) e23.symm e12.symm

/-- For any `P₄ = (v₀, v₁, v₂, v₃)` in `H₂` and `u ∈ S₁(c)` (`c ∉ {v₀, v₁, v₂, v₃}`), `u` has no
edge to `S₂(v₀, v₁)`, `S₂(v₁, v₂)`, or `S₂(v₂, v₃)`. -/
private lemma m2_p4_no_Iout_adj_s2 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {v₀ v₁ v₂ v₃ c x₁ m x₂ u : α}
    (hv₀I : v₀ ∈ I) (hv₁I : v₁ ∈ I) (hv₂I : v₂ ∈ I) (hv₃I : v₃ ∈ I) (hcI : c ∈ I)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hc0 : c ≠ v₀) (hc1 : c ≠ v₁) (hc2 : c ≠ v₂) (hc3 : c ≠ v₃)
    (hx₁ : x₁ ∈ s2Set G I v₀ v₁) (hm : m ∈ s2Set G I v₁ v₂) (hx₂ : x₂ ∈ s2Set G I v₂ v₃)
    (hu : u ∈ s1Set G I c) :
    ¬G.Adj u x₁ ∧ ¬G.Adj u m ∧ ¬G.Adj u x₂ := by
  have hx₁I := (mem_s2Set.mp hx₁).1
  have hmI := (mem_s2Set.mp hm).1
  have hx₂I := (mem_s2Set.mp hx₂).1
  have huI := (mem_s1Set.mp hu).1
  have hF := m2_p4_forced_edges ht5 hIind hv₀I hv₁I hv₂I hv₃I h01 h02 h03 h12 h13 h23 hx₁ hm hx₂
  have hno_left : ∀ {w₀ w₁ w₂ w₃ y₁ k y₂ : α},
      w₀ ∈ I → w₁ ∈ I → w₂ ∈ I → w₃ ∈ I →
      w₀ ≠ w₁ → w₀ ≠ w₂ → w₀ ≠ w₃ → w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      c ≠ w₀ → c ≠ w₁ → c ≠ w₂ → c ≠ w₃ →
      y₁ ∈ s2Set G I w₀ w₁ → k ∈ s2Set G I w₁ w₂ → y₂ ∈ s2Set G I w₂ w₃ →
      ¬G.Adj u y₁ := by
    intro w₀ w₁ w₂ w₃ y₁ k y₂ hw₀I hw₁I hw₂I hw₃I h01' h02' h03' h12' h13' h23'
      hc0' hc1' hc2' hc3' hy₁ hk hy₂ huy₁
    have hy₁I := (mem_s2Set.mp hy₁).1
    have hkI := (mem_s2Set.mp hk).1
    have hy₂I := (mem_s2Set.mp hy₂).1
    have hF' := m2_p4_forced_edges ht5 hIind hw₀I hw₁I hw₂I hw₃I h01' h02' h03' h12' h13' h23' hy₁ hk hy₂
    by_cases huy₂ : G.Adj u y₂
    · exact no_subdividedClaw6_of_tree_le_five ht5
        (s1_adj hu) huy₁ huy₂ (s2_adj_left hy₁) (s2_adj_right hy₂)
        hF'.1
        (fun h => s2_not_adj_I hy₁ hcI hc0' hc1' h.symm)
        (fun h => s2_not_adj_I hy₂ hcI hc2' hc3' h.symm)
        (s1_not_adj_I hu hw₀I hc0'.symm) (hIind hcI hw₀I hc0')
        (s2_not_adj_I hy₂ hw₀I h02' h03')
        (s1_not_adj_I hu hw₃I hc3'.symm) (hIind hcI hw₃I hc3')
        (s2_not_adj_I hy₁ hw₃I h03'.symm h13'.symm) (hIind hw₀I hw₃I h03')
        (I_ne_S hcI hy₁I) (I_ne_S hcI hy₂I) (s2_ne_s2_of_not_mem hy₁ hy₂ h02' h03')
        (S_ne_I huI hw₀I) hc0' (S_ne_I hy₂I hw₀I)
        (S_ne_I huI hw₃I) hc3' (S_ne_I hy₁I hw₃I) h03'
    · by_cases huk : G.Adj u k
      · exact no_subdividedClaw6_of_tree_le_five ht5
          (s2_adj_left hk) huk.symm hF'.2.2 (s1_adj hu) (s2_adj_right hy₂)
          huy₂
          (fun h => s1_not_adj_I hu hw₁I hc1'.symm h.symm)
          (fun h => s2_not_adj_I hy₂ hw₁I h12' h13' h.symm)
          (s2_not_adj_I hk hcI hc1' hc2') (hIind hw₁I hcI hc1'.symm)
          (s2_not_adj_I hy₂ hcI hc2' hc3')
          (s2_not_adj_I hk hw₃I h13'.symm h23'.symm) (hIind hw₁I hw₃I h13')
          (s1_not_adj_I hu hw₃I hc3'.symm) (hIind hcI hw₃I hc3')
          (I_ne_S hw₁I huI) (I_ne_S hw₁I hy₂I) (s2_ne_s1 h23' hy₂ hu).symm
          (S_ne_I hkI hcI) hc1'.symm (S_ne_I hy₂I hcI)
          (S_ne_I hkI hw₃I) h13' (S_ne_I huI hw₃I) hc3'
      · exact no_P6_of_tree_le_five ht5
          (s1_adj hu).symm huy₁ hF'.2.1 hF'.2.2 (s2_adj_right hy₂)
          (fun h => s2_not_adj_I hy₁ hcI hc0' hc1' h.symm)
          (fun h => s2_not_adj_I hk hcI hc1' hc2' h.symm)
          (fun h => s2_not_adj_I hy₂ hcI hc2' hc3' h.symm)
          (hIind hcI hw₃I hc3')
          huk huy₂ (s1_not_adj_I hu hw₃I hc3'.symm)
          hF'.1 (s2_not_adj_I hy₁ hw₃I h03'.symm h13'.symm)
          (s2_not_adj_I hk hw₃I h13'.symm h23'.symm)
          (I_ne_S hcI hy₁I) (I_ne_S hcI hkI) (I_ne_S hcI hy₂I) hc3'
          (s2_ne_s1 h12' hk hu).symm (s2_ne_s1 h23' hy₂ hu).symm (S_ne_I huI hw₃I)
          (s2_ne_s2_of_not_mem hy₁ hy₂ h02' h03') (S_ne_I hy₁I hw₃I) (S_ne_I hkI hw₃I)
  have hnx1 : ¬G.Adj u x₁ :=
    hno_left hv₀I hv₁I hv₂I hv₃I h01 h02 h03 h12 h13 h23 hc0 hc1 hc2 hc3 hx₁ hm hx₂
  have hnx2 : ¬G.Adj u x₂ :=
    hno_left hv₃I hv₂I hv₁I hv₀I h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm
      hc3 hc2 hc1 hc0 (s2_comm hx₂) (s2_comm hm) (s2_comm hx₁)
  refine ⟨hnx1, ?_, hnx2⟩
  intro hum
  exact no_subdividedClaw6_of_tree_le_five ht5
    hF.2.1.symm hum.symm hF.2.2 (s1_adj hu) (s2_adj_right hx₂)
    hnx2 (fun h => hnx1 h.symm) hF.1
    (s2_not_adj_I hm hcI hc1 hc2) (s2_not_adj_I hx₁ hcI hc0 hc1) (s2_not_adj_I hx₂ hcI hc2 hc3)
    (s2_not_adj_I hm hv₃I h13.symm h23.symm) (s2_not_adj_I hx₁ hv₃I h03.symm h13.symm)
    (s1_not_adj_I hu hv₃I hc3.symm) (hIind hcI hv₃I hc3)
    (s2_ne_s1 h01 hx₁ hu) (s2_ne_s2_of_not_mem hx₁ hx₂ h02 h03) (s2_ne_s1 h23 hx₂ hu).symm
    (S_ne_I hmI hcI) (S_ne_I hx₁I hcI) (S_ne_I hx₂I hcI)
    (S_ne_I hmI hv₃I) (S_ne_I hx₁I hv₃I) (S_ne_I huI hv₃I) hc3

/-- For any `P₄ = (v₀, v₁, v₂, v₃)` in `H₂` and `u ∈ S₁(c)` (`c ∉ {v₀, v₁, v₂, v₃}`), `u` has no
edge to `S₁(v₀)` or `S₁(v₁)`. -/
private lemma m2_p4_no_Iout_adj_s1 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {v₀ v₁ v₂ v₃ c x₁ m x₂ u v : α}
    (hv₀I : v₀ ∈ I) (hv₁I : v₁ ∈ I) (hv₂I : v₂ ∈ I) (hv₃I : v₃ ∈ I) (hcI : c ∈ I)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hc0 : c ≠ v₀) (hc1 : c ≠ v₁) (hc2 : c ≠ v₂) (hc3 : c ≠ v₃)
    (hx₁ : x₁ ∈ s2Set G I v₀ v₁) (hm : m ∈ s2Set G I v₁ v₂) (hx₂ : x₂ ∈ s2Set G I v₂ v₃)
    (hu : u ∈ s1Set G I c)
    (hv : v ∈ s1Set G I v₀ ∨ v ∈ s1Set G I v₁) : ¬G.Adj u v := by
  intro huv
  have hx₁I := (mem_s2Set.mp hx₁).1
  have hmI := (mem_s2Set.mp hm).1
  have hx₂I := (mem_s2Set.mp hx₂).1
  have huI := (mem_s1Set.mp hu).1
  have hF := m2_p4_forced_edges ht5 hIind hv₀I hv₁I hv₂I hv₃I h01 h02 h03 h12 h13 h23 hx₁ hm hx₂
  have hnoS2 := m2_p4_no_Iout_adj_s2 ht5 hIind hv₀I hv₁I hv₂I hv₃I hcI
    h01 h02 h03 h12 h13 h23 hc0 hc1 hc2 hc3 hx₁ hm hx₂ hu
  -- Shared step: for `a ∈ {v₀, v₁}` and `v ∈ S₁(a)`, `¬G.Adj v x₂` and `¬G.Adj v m`!
  have hno_vx2_vm : ∀ {a : α}, a ∈ I → a ≠ c → a ≠ v₂ → a ≠ v₃ →
      v ∈ s1Set G I a → ¬G.Adj v x₂ ∧ ¬G.Adj v m := by
    intro a haI hac ha2 ha3 hva
    have hvI := (mem_s1Set.mp hva).1
    have hnvx2 : ¬G.Adj v x₂ := by
      intro hvx2
      exact no_subdividedClaw6_of_tree_le_five ht5
        (s1_adj hva) huv.symm hvx2 (s1_adj hu) (s2_adj_right hx₂)
        hnoS2.2.2
        (fun h => s1_not_adj_I hu haI hac h.symm)
        (fun h => s2_not_adj_I hx₂ haI ha2 ha3 h.symm)
        (s1_not_adj_I hva hcI hac.symm) (hIind haI hcI hac)
        (s2_not_adj_I hx₂ hcI hc2 hc3)
        (s1_not_adj_I hva hv₃I ha3.symm) (hIind haI hv₃I ha3)
        (s1_not_adj_I hu hv₃I hc3.symm) (hIind hcI hv₃I hc3)
        (I_ne_S haI huI) (I_ne_S haI hx₂I) (s2_ne_s1 h23 hx₂ hu).symm
        (S_ne_I hvI hcI) hac (S_ne_I hx₂I hcI)
        (S_ne_I hvI hv₃I) ha3 (S_ne_I huI hv₃I) hc3
    refine ⟨hnvx2, fun hvm => ?_⟩
    exact no_P6_of_tree_le_five ht5
      (s1_adj hu).symm huv hvm hF.2.2 (s2_adj_right hx₂)
      (fun h => s1_not_adj_I hva hcI hac.symm h.symm)
      (fun h => s2_not_adj_I hm hcI hc1 hc2 h.symm)
      (fun h => s2_not_adj_I hx₂ hcI hc2 hc3 h.symm)
      (hIind hcI hv₃I hc3)
      hnoS2.2.1 hnoS2.2.2 (s1_not_adj_I hu hv₃I hc3.symm)
      hnvx2 (s1_not_adj_I hva hv₃I ha3.symm) (s2_not_adj_I hm hv₃I h13.symm h23.symm)
      (I_ne_S hcI hvI) (I_ne_S hcI hmI) (I_ne_S hcI hx₂I) hc3
      (s2_ne_s1 h12 hm hu).symm (s2_ne_s1 h23 hx₂ hu).symm (S_ne_I huI hv₃I)
      (s2_ne_s1 h23 hx₂ hva).symm (S_ne_I hvI hv₃I) (S_ne_I hmI hv₃I)
  rcases hv with hv0 | hv1
  · have hvI := (mem_s1Set.mp hv0).1
    have ⟨hnvx2, hnvm⟩ := hno_vx2_vm hv₀I hc0.symm h02 h03 hv0
    by_cases hvx1 : G.Adj v x₁
    · exact no_P6_of_tree_le_five ht5
        (s1_adj hu).symm huv hvx1 hF.2.1 hF.2.2
        (fun h => s1_not_adj_I hv0 hcI hc0 h.symm)
        (fun h => s2_not_adj_I hx₁ hcI hc0 hc1 h.symm)
        (fun h => s2_not_adj_I hm hcI hc1 hc2 h.symm)
        (fun h => s2_not_adj_I hx₂ hcI hc2 hc3 h.symm)
        hnoS2.1 hnoS2.2.1 hnoS2.2.2 hnvm hnvx2 hF.1
        (I_ne_S hcI hvI) (I_ne_S hcI hx₁I) (I_ne_S hcI hmI) (I_ne_S hcI hx₂I)
        (s2_ne_s1 h01 hx₁ hu).symm (s2_ne_s1 h12 hm hu).symm (s2_ne_s1 h23 hx₂ hu).symm
        (s2_ne_s1 h12 hm hv0).symm (s2_ne_s1 h23 hx₂ hv0).symm (s2_ne_s2_of_not_mem hx₁ hx₂ h02 h03)
    · exact no_P6_of_tree_le_five ht5
        (s1_adj hu).symm huv (s1_adj hv0) (s2_adj_left hx₁).symm hF.2.1
        (fun h => s1_not_adj_I hv0 hcI hc0 h.symm)
        (hIind hcI hv₀I hc0)
        (fun h => s2_not_adj_I hx₁ hcI hc0 hc1 h.symm)
        (fun h => s2_not_adj_I hm hcI hc1 hc2 h.symm)
        (s1_not_adj_I hu hv₀I hc0.symm) hnoS2.1 hnoS2.2.1
        hvx1 hnvm (fun h => s2_not_adj_I hm hv₀I h01 h02 h.symm)
        (I_ne_S hcI hvI) hc0 (I_ne_S hcI hx₁I) (I_ne_S hcI hmI)
        (S_ne_I huI hv₀I) (s2_ne_s1 h01 hx₁ hu).symm (s2_ne_s1 h12 hm hu).symm
        (s2_ne_s1 h01 hx₁ hv0).symm (s2_ne_s1 h12 hm hv0).symm (I_ne_S hv₀I hmI)
  · have hvI := (mem_s1Set.mp hv1).1
    have ⟨hnvx2, hnvm⟩ := hno_vx2_vm hv₁I hc1.symm h12 h13 hv1
    exact no_P6_of_tree_le_five ht5
      (s1_adj hu).symm huv (s1_adj hv1) (s2_adj_left hm).symm hF.2.2
      (fun h => s1_not_adj_I hv1 hcI hc1 h.symm)
      (hIind hcI hv₁I hc1)
      (fun h => s2_not_adj_I hm hcI hc1 hc2 h.symm)
      (fun h => s2_not_adj_I hx₂ hcI hc2 hc3 h.symm)
      (s1_not_adj_I hu hv₁I hc1.symm) hnoS2.2.1 hnoS2.2.2
      hnvm hnvx2 (fun h => s2_not_adj_I hx₂ hv₁I h12 h13 h.symm)
      (I_ne_S hcI hvI) hc1 (I_ne_S hcI hmI) (I_ne_S hcI hx₂I)
      (S_ne_I huI hv₁I) (s2_ne_s1 h12 hm hu).symm (s2_ne_s1 h23 hx₂ hu).symm
      (s2_ne_s1 h12 hm hv1).symm (s2_ne_s1 h23 hx₂ hv1).symm (I_ne_S hv₁I hx₂I)

/-- **Lemma M1.2 (5)**: Whenever `H₂` contains a `P₄`, `I_out = ∅` (every vertex of `I` has an
`H₂`-neighbor). -/
private lemma m2_no_Iout_of_P4 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hconn : G.Connected) (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {v₀ v₁ v₂ v₃ : α}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (e01 : (h2Graph G I).Adj v₀ v₁) (e12 : (h2Graph G I).Adj v₁ v₂) (e23 : (h2Graph G I).Adj v₂ v₃) :
    ∀ a ∈ I, ∃ b : α, (h2Graph G I).Adj a b := by
  classical
  let Iout : Finset α := I.filter (fun c => ∀ b : α, ¬(h2Graph G I).Adj c b)
  suffices hemp : Iout = ∅ by
    intro a haI
    by_contra hnone
    push Not at hnone
    have haOut : a ∈ Iout := Finset.mem_filter.mpr ⟨haI, hnone⟩
    rw [hemp] at haOut
    exact Finset.notMem_empty a haOut
  by_contra hne
  obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let Uout : Finset α := Iout ∪ Iout.biUnion (s1Set G I)
  have hc₀U : c₀ ∈ Uout := Finset.mem_union_left _ hc₀
  have hv₀I : v₀ ∈ I := e01.1
  have hv₀_notU : v₀ ∉ Uout := by
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact (Finset.mem_filter.mp h1).2 v₁ e01
    · obtain ⟨c, _, hv₀S⟩ := Finset.mem_biUnion.mp h2
      exact (mem_s1Set.mp hv₀S).1 hv₀I
  obtain ⟨u, huU, w, hw_notU, huw⟩ := exists_edge_of_connected_partition hconn hc₀U hv₀_notU
  have huS1 : ∃ c ∈ Iout, u ∈ s1Set G I c := by
    rcases Finset.mem_union.mp huU with huOut | huBi
    · exfalso
      have huI := (Finset.mem_filter.mp huOut).1
      have hwI : w ∉ I := fun h => hIind huI h huw.ne huw
      have hwM := pureS1_of_no_h2_adj ht5 hIind hImax hle2 huI (Finset.mem_filter.mp huOut).2 w hwI huw.symm
      exact hw_notU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huOut, mem_s1Set.mpr ⟨hwI, hwM⟩⟩))
    · exact Finset.mem_biUnion.mp huBi
  obtain ⟨c, hcOut, hu_s1⟩ := huS1
  have hcI : c ∈ I := (Finset.mem_filter.mp hcOut).1
  have hc_no : ∀ b, ¬(h2Graph G I).Adj c b := (Finset.mem_filter.mp hcOut).2
  have hwI : w ∉ I := fun h => by
    have hwc : w = c := by
      have hm : w ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨h, huw⟩
      rw [(mem_s1Set.mp hu_s1).2, Finset.mem_singleton] at hm
      exact hm
    exact hw_notU (Finset.mem_union_left _ (hwc.symm ▸ hcOut))
  -- Helper: kill `u ~ w` whenever `w ∈ S₁(p₀) ∨ w ∈ S₁(p₁) ∨ w ∈ S₂(p₀, p₁) ∨ w ∈ S₂(p₁, p₂)` for a `P₄`!
  have hkill_P4 : ∀ {p₀ p₁ p₂ p₃ : α},
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₀ ≠ p₃ → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      (h2Graph G I).Adj p₀ p₁ → (h2Graph G I).Adj p₁ p₂ → (h2Graph G I).Adj p₂ p₃ →
      (w ∈ s1Set G I p₀ ∨ w ∈ s1Set G I p₁ ∨ w ∈ s2Set G I p₀ p₁ ∨ w ∈ s2Set G I p₁ p₂) → False := by
    intro p₀ p₁ p₂ p₃ hp01 hp02 hp03 hp12 hp13 hp23 ep01 ep12 ep23 hw_case
    have hc0 : c ≠ p₀ := fun h => hc_no p₁ (h.symm ▸ ep01)
    have hc1 : c ≠ p₁ := fun h => hc_no p₂ (h.symm ▸ ep12)
    have hc2 : c ≠ p₂ := fun h => hc_no p₃ (h.symm ▸ ep23)
    have hc3 : c ≠ p₃ := fun h => hc_no p₂ (h.symm ▸ ep23.symm)
    obtain ⟨hp0I, hp1I, _, x₁, hx₁I, hx₁M⟩ := ep01
    obtain ⟨_, hp2I, _, m, hmI, hmM⟩ := ep12
    obtain ⟨_, hp3I, _, x₂, hx₂I, hx₂M⟩ := ep23
    have hx₁' : x₁ ∈ s2Set G I p₀ p₁ := mem_s2Set.mpr ⟨hx₁I, hx₁M⟩
    have hm' : m ∈ s2Set G I p₁ p₂ := mem_s2Set.mpr ⟨hmI, hmM⟩
    have hx₂' : x₂ ∈ s2Set G I p₂ p₃ := mem_s2Set.mpr ⟨hx₂I, hx₂M⟩
    rcases hw_case with hw0 | hw1 | hw01 | hw12
    · exact m2_p4_no_Iout_adj_s1 ht5 hIind hp0I hp1I hp2I hp3I hcI
        hp01 hp02 hp03 hp12 hp13 hp23 hc0 hc1 hc2 hc3 hx₁' hm' hx₂' hu_s1 (Or.inl hw0) huw
    · exact m2_p4_no_Iout_adj_s1 ht5 hIind hp0I hp1I hp2I hp3I hcI
        hp01 hp02 hp03 hp12 hp13 hp23 hc0 hc1 hc2 hc3 hx₁' hm' hx₂' hu_s1 (Or.inr hw1) huw
    · exact (m2_p4_no_Iout_adj_s2 ht5 hIind hp0I hp1I hp2I hp3I hcI
        hp01 hp02 hp03 hp12 hp13 hp23 hc0 hc1 hc2 hc3 hw01 hm' hx₂' hu_s1).1 huw
    · exact (m2_p4_no_Iout_adj_s2 ht5 hIind hp0I hp1I hp2I hp3I hcI
        hp01 hp02 hp03 hp12 hp13 hp23 hc0 hc1 hc2 hc3 hx₁' hw12 hx₂' hu_s1).2.1 huw
  have h1 := (indepNbhd_card_bounds ht5 hIind hImax hwI).1
  have h2 := hle2 w hwI
  by_cases hw1 : (indepNbhd G I w).card = 1
  · obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hw1
    have haI : a ∈ I := (mem_indepNbhd.mp (haEq.symm ▸ Finset.mem_singleton_self a)).1
    have hw_s1 : w ∈ s1Set G I a := mem_s1Set.mpr ⟨hwI, haEq⟩
    have ha_deg : ∃ b, (h2Graph G I).Adj a b := by
      by_contra hno; push Not at hno
      have haOut : a ∈ Iout := Finset.mem_filter.mpr ⟨haI, hno⟩
      exact hw_notU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, haOut, hw_s1⟩))
    rcases m2_p4_vertex_attach hconn ht5 hIind hImax hle2 h01 h02 h03 h12 h13 h23 e01 e12 e23 ha_deg with
      haIn | ⟨haNot, haAdj⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at haIn
      rcases haIn with rfl | rfl | rfl | rfl
      · exact hkill_P4 h01 h02 h03 h12 h13 h23 e01 e12 e23 (Or.inl hw_s1)
      · exact hkill_P4 h01 h02 h03 h12 h13 h23 e01 e12 e23 (Or.inr (Or.inl hw_s1))
      · exact hkill_P4 h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm
          e23.symm e12.symm e01.symm (Or.inr (Or.inl hw_s1))
      · exact hkill_P4 h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm
          e23.symm e12.symm e01.symm (Or.inl hw_s1)
    · have ha1 : a ≠ v₁ := fun h => haNot (by simp [h])
      have ha2 : a ≠ v₂ := fun h => haNot (by simp [h])
      have ha3 : a ≠ v₃ := fun h => haNot (by simp [h])
      have ha0 : a ≠ v₀ := fun h => haNot (by simp [h])
      rcases haAdj with hav1 | hav2
      · exact hkill_P4 ha1 ha2 ha3 h12 h13 h23 hav1 e12 e23 (Or.inl hw_s1)
      · exact hkill_P4 ha2 ha1 ha0 h12.symm h02.symm h01.symm hav2 e12.symm e01.symm (Or.inl hw_s1)
  · have hw2 : (indepNbhd G I w).card = 2 := by omega
    obtain ⟨a, b, hab, hMeq⟩ := exists_pair_of_card_eq_two hw2
    have haI : a ∈ I := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_self a {b})).1
    have hbI : b ∈ I := (mem_indepNbhd.mp (hMeq.symm ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    have eab : (h2Graph G I).Adj a b := ⟨haI, hbI, hab, w, hwI, hMeq⟩
    have hw_s2 : w ∈ s2Set G I a b := mem_s2Set.mpr ⟨hwI, hMeq⟩
    have haAtt := m2_p4_vertex_attach hconn ht5 hIind hImax hle2 h01 h02 h03 h12 h13 h23 e01 e12 e23 ⟨b, eab⟩
    have hbAtt := m2_p4_vertex_attach hconn ht5 hIind hImax hle2 h01 h02 h03 h12 h13 h23 e01 e12 e23 ⟨a, eab.symm⟩
    rcases haAtt with haIn | ⟨haNot, haAdj⟩
    · rcases hbAtt with hbIn | ⟨hbNot, hbAdj⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at haIn hbIn
        rcases haIn with rfl | rfl | rfl | rfl <;> rcases hbIn with rfl | rfl | rfl | rfl
        · exact hab rfl
        · exact hkill_P4 h01 h02 h03 h12 h13 h23 e01 e12 e23 (Or.inr (Or.inr (Or.inl hw_s2)))
        · exact hkill_P4 h01.symm h12 h13 h02 h03 h23 e01.symm eab e23 (Or.inr (Or.inr (Or.inr hw_s2)))
        · exact hkill_P4 h03 h02 h01 h23.symm h13.symm h12.symm eab e23.symm e12.symm
            (Or.inr (Or.inr (Or.inl hw_s2)))
        · exact hkill_P4 h01 h02 h03 h12 h13 h23 e01 e12 e23 (Or.inr (Or.inr (Or.inl (s2_comm hw_s2))))
        · exact hab rfl
        · exact hkill_P4 h01 h02 h03 h12 h13 h23 e01 e12 e23 (Or.inr (Or.inr (Or.inr hw_s2)))
        · exact hkill_P4 h01 h03 h02 h13 h12 h23.symm e01 eab e23.symm (Or.inr (Or.inr (Or.inr hw_s2)))
        · exact hkill_P4 h01.symm h12 h13 h02 h03 h23 e01.symm eab.symm e23
            (Or.inr (Or.inr (Or.inr (s2_comm hw_s2))))
        · exact hkill_P4 h01 h02 h03 h12 h13 h23 e01 e12 e23 (Or.inr (Or.inr (Or.inr (s2_comm hw_s2))))
        · exact hab rfl
        · exact hkill_P4 h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm
            e23.symm e12.symm e01.symm (Or.inr (Or.inr (Or.inl (s2_comm hw_s2))))
        · exact hkill_P4 h03 h02 h01 h23.symm h13.symm h12.symm eab.symm e23.symm e12.symm
            (Or.inr (Or.inr (Or.inl (s2_comm hw_s2))))
        · exact hkill_P4 h01 h03 h02 h13 h12 h23.symm e01 eab.symm e23.symm
            (Or.inr (Or.inr (Or.inr (s2_comm hw_s2))))
        · exact hkill_P4 h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm
            e23.symm e12.symm e01.symm (Or.inr (Or.inr (Or.inl hw_s2)))
        · exact hab rfl
      · have hb0 : b ≠ v₀ := fun h => hbNot (by simp [h])
        have hb1 : b ≠ v₁ := fun h => hbNot (by simp [h])
        have hb2 : b ≠ v₂ := fun h => hbNot (by simp [h])
        have hb3 : b ≠ v₃ := fun h => hbNot (by simp [h])
        simp only [Finset.mem_insert, Finset.mem_singleton] at haIn
        rcases haIn with rfl | rfl | rfl | rfl
        · exact m2_no_P5 ht5 hIind hb0 hb1 hb2 hb3 h01 h02 h03 h12 h13 h23 eab.symm e01 e12 e23
        · exact hkill_P4 hb1 hb2 hb3 h12 h13 h23 eab.symm e12 e23 (Or.inr (Or.inr (Or.inl (s2_comm hw_s2))))
        · exact hkill_P4 hb2 hb1 hb0 h12.symm h02.symm h01.symm eab.symm e12.symm e01.symm
            (Or.inr (Or.inr (Or.inl (s2_comm hw_s2))))
        · exact m2_no_P5 ht5 hIind h01 h02 h03 hb0.symm h12 h13 hb1.symm h23 hb2.symm hb3.symm
            e01 e12 e23 eab
    · have ha0 : a ≠ v₀ := fun h => haNot (by simp [h])
      have ha1 : a ≠ v₁ := fun h => haNot (by simp [h])
      have ha2 : a ≠ v₂ := fun h => haNot (by simp [h])
      have ha3 : a ≠ v₃ := fun h => haNot (by simp [h])
      rcases hbAtt with hbIn | ⟨hbNot, _⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hbIn
        rcases hbIn with rfl | rfl | rfl | rfl
        · exact m2_no_P5 ht5 hIind ha0 ha1 ha2 ha3 h01 h02 h03 h12 h13 h23 eab e01 e12 e23
        · exact hkill_P4 ha1 ha2 ha3 h12 h13 h23 eab e12 e23 (Or.inr (Or.inr (Or.inl hw_s2)))
        · exact hkill_P4 ha2 ha1 ha0 h12.symm h02.symm h01.symm eab e12.symm e01.symm
            (Or.inr (Or.inr (Or.inl hw_s2)))
        · exact m2_no_P5 ht5 hIind h01 h02 h03 ha0.symm h12 h13 ha1.symm h23 ha2.symm ha3.symm
            e01 e12 e23 eab.symm
      · have hb0 : b ≠ v₀ := fun h => hbNot (by simp [h])
        have hb1 : b ≠ v₁ := fun h => hbNot (by simp [h])
        have hb2 : b ≠ v₂ := fun h => hbNot (by simp [h])
        have hb3 : b ≠ v₃ := fun h => hbNot (by simp [h])
        rcases haAdj with hav1 | hav2
        · exact m2_no_P5 ht5 hIind hab.symm hb1 hb2 hb3 ha1 ha2 ha3 h12 h13 h23 eab.symm hav1 e12 e23
        · exact m2_no_P5 ht5 hIind hab.symm hb2 hb1 hb0 ha2 ha1 ha0 h12.symm h02.symm h01.symm
            eab.symm hav2 e12.symm e01.symm

/-! ### Section 4: Subcase M2-Ia — Double-Star -/

/-- Clique property of `insert a (s1Set G I a)` directly via `s1_adj_of_max_indep`. -/
private lemma s1Set_insert_clique {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    {a : α} (haI : a ∈ I) :
    ∀ x ∈ insert a (s1Set G I a), ∀ y ∈ insert a (s1Set G I a), x ≠ y → G.Adj x y := by
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hxS
  · rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact (hxy rfl).elim
    · exact (s1_adj hyS).symm
  · rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact s1_adj hxS
    · exact s1_adj_of_max_indep hIind hImax haI
        (mem_s1Set.mp hxS).1 (mem_s1Set.mp hyS).1 (mem_s1Set.mp hxS).2 (mem_s1Set.mp hyS).2 hxy

/-- One-sided `S₁` adjacency/non-adjacency properties in a Double-Star `(c₁, c₂, L₁, L₂)`
(symmetric under swapping `c₁ ↔ c₂, L₁ ↔ L₂`). -/
private lemma m2_doubleStar_s1_side {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {c₁ c₂ : α} {L₁ L₂ : Finset α}
    (hc₁I : c₁ ∈ I) (hc₂I : c₂ ∈ I) (hc12 : c₁ ≠ c₂)
    (hL₁sub : L₁ ⊆ I) (hL₂sub : L₂ ⊆ I)
    (hc₁L₁ : c₁ ∉ L₁) (hc₂L₁ : c₂ ∉ L₁) (hc₁L₂ : c₁ ∉ L₂) (hc₂L₂ : c₂ ∉ L₂)
    (hL12_disj : Disjoint L₁ L₂)
    (hL₁ne : L₁.Nonempty) (hL₂ne : L₂.Nonempty)
    (hM_ne : (s2Set G I c₁ c₂).Nonempty)
    (hS₂L₁_ne : ∀ a ∈ L₁, (s2Set G I c₁ a).Nonempty)
    (hS₂L₂_ne : ∀ b ∈ L₂, (s2Set G I c₂ b).Nonempty) :
    (∀ v ∈ s1Set G I c₁, ∀ b ∈ L₂, ∀ y ∈ s2Set G I c₂ b, ¬G.Adj v y) ∧
    (∀ a ∈ L₁, ∀ u ∈ s1Set G I a, ∀ b ∈ L₂, ∀ y ∈ s2Set G I c₂ b, ¬G.Adj u y) ∧
    (∀ a ∈ L₁, ∀ u ∈ s1Set G I a, ∀ m ∈ s2Set G I c₁ c₂, ¬G.Adj u m) ∧
    (∀ a ∈ L₁, ∀ u ∈ s1Set G I a, ∀ a' ∈ L₁, a' ≠ a → ∀ x' ∈ s2Set G I c₁ a', ¬G.Adj u x') ∧
    (∀ a ∈ L₁, ∀ u ∈ s1Set G I a, ∀ x ∈ s2Set G I c₁ a, G.Adj u x) := by
  have hne_ac1 : ∀ a ∈ L₁, a ≠ c₁ := fun a ha h => hc₁L₁ (h ▸ ha)
  have hne_ac2 : ∀ a ∈ L₁, a ≠ c₂ := fun a ha h => hc₂L₁ (h ▸ ha)
  have hne_bc1 : ∀ b ∈ L₂, b ≠ c₁ := fun b hb h => hc₁L₂ (h ▸ hb)
  have hne_bc2 : ∀ b ∈ L₂, b ≠ c₂ := fun b hb h => hc₂L₂ (h ▸ hb)
  have hne_ab : ∀ a ∈ L₁, ∀ b ∈ L₂, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hL12_disj ha (h.symm ▸ hb)
  have hP4 : ∀ a ∈ L₁, ∀ x ∈ s2Set G I c₁ a, ∀ m ∈ s2Set G I c₁ c₂, ∀ b ∈ L₂, ∀ y ∈ s2Set G I c₂ b,
      ¬G.Adj x y ∧ G.Adj x m ∧ G.Adj m y := fun a ha x hx m hm b hb y hy =>
    m2_p4_forced_edges ht5 hIind (hL₁sub ha) hc₁I hc₂I (hL₂sub hb)
      (hne_ac1 a ha) (hne_ac2 a ha) (hne_ab a ha b hb) hc12 (hne_bc1 b hb).symm (hne_bc2 b hb).symm
      (s2_comm hx) hm hy
  -- 1. `v ∈ S₁(c₁)` has no edge to `y ∈ S₂(c₂, b)`.
  have h1 : ∀ v ∈ s1Set G I c₁, ∀ b ∈ L₂, ∀ y ∈ s2Set G I c₂ b, ¬G.Adj v y := by
    intro v hv b hb y hy hvy
    obtain ⟨a₀, ha₀⟩ := hL₁ne
    obtain ⟨x, hx⟩ := hS₂L₁_ne a₀ ha₀
    obtain ⟨m, hm⟩ := hM_ne
    have hnx_y := (hP4 a₀ ha₀ x hx m hm b hb y hy).1
    have hvI := (mem_s1Set.mp hv).1
    have hxI := (mem_s2Set.mp hx).1
    have hyI := (mem_s2Set.mp hy).1
    have ha₀I := hL₁sub ha₀
    have hbI := hL₂sub hb
    by_cases hvx : G.Adj v x
    · exact no_broom6_of_tree_le_five ht5
        (s2_adj_right hx).symm hvx.symm hvy (s2_adj_left hy) (s2_adj_right hy)
        (fun h => s1_not_adj_I hv ha₀I (hne_ac1 a₀ ha₀) h.symm)
        (fun h => s2_not_adj_I hy ha₀I (hne_ac2 a₀ ha₀) (hne_ab a₀ ha₀ b hb) h.symm)
        (hIind ha₀I hc₂I (hne_ac2 a₀ ha₀)) (hIind ha₀I hbI (hne_ab a₀ ha₀ b hb))
        hnx_y
        (s2_not_adj_I hx hc₂I hc12.symm (hne_ac2 a₀ ha₀).symm)
        (s2_not_adj_I hx hbI (hne_bc1 b hb) (hne_ab a₀ ha₀ b hb).symm)
        (s1_not_adj_I hv hc₂I hc12.symm) (s1_not_adj_I hv hbI (hne_bc1 b hb))
        (hIind hc₂I hbI (hne_bc2 b hb).symm)
        (I_ne_S ha₀I hvI) (I_ne_S ha₀I hyI) (hne_ac2 a₀ ha₀) (hne_ab a₀ ha₀ b hb)
        (s2_ne_s2_of_not_mem hx hy hc12 (hne_bc1 b hb).symm) (S_ne_I hxI hc₂I) (S_ne_I hxI hbI)
        (S_ne_I hvI hc₂I) (S_ne_I hvI hbI) (hne_bc2 b hb).symm
    · exact no_P6_of_tree_le_five ht5
        (s2_adj_right hx).symm (s2_adj_left hx) (s1_adj hv).symm hvy (s2_adj_right hy)
        (hIind ha₀I hc₁I (hne_ac1 a₀ ha₀))
        (fun h => s1_not_adj_I hv ha₀I (hne_ac1 a₀ ha₀) h.symm)
        (fun h => s2_not_adj_I hy ha₀I (hne_ac2 a₀ ha₀) (hne_ab a₀ ha₀ b hb) h.symm)
        (hIind ha₀I hbI (hne_ab a₀ ha₀ b hb))
        (fun h => hvx h.symm) hnx_y (s2_not_adj_I hx hbI (hne_bc1 b hb) (hne_ab a₀ ha₀ b hb).symm)
        (fun h => s2_not_adj_I hy hc₁I hc12 (hne_bc1 b hb).symm h.symm) (hIind hc₁I hbI (hne_bc1 b hb).symm)
        (s1_not_adj_I hv hbI (hne_bc1 b hb))
        (hne_ac1 a₀ ha₀) (I_ne_S ha₀I hvI) (I_ne_S ha₀I hyI) (hne_ab a₀ ha₀ b hb)
        (s2_ne_s1 (hne_ac1 a₀ ha₀).symm hx hv) (s2_ne_s2_of_not_mem hx hy hc12 (hne_bc1 b hb).symm)
        (S_ne_I hxI hbI) (I_ne_S hc₁I hyI) (hne_bc1 b hb).symm (S_ne_I hvI hbI)
  -- 2. `u ∈ S₁(a)` (`a ∈ L₁`) has no edge to `y ∈ S₂(c₂, b)`.
  have h2 : ∀ a ∈ L₁, ∀ u ∈ s1Set G I a, ∀ b ∈ L₂, ∀ y ∈ s2Set G I c₂ b, ¬G.Adj u y := by
    intro a ha u hu b hb y hy huy
    obtain ⟨x, hx⟩ := hS₂L₁_ne a ha
    obtain ⟨m, hm⟩ := hM_ne
    have hnx_y := (hP4 a ha x hx m hm b hb y hy).1
    have huI := (mem_s1Set.mp hu).1
    have hxI := (mem_s2Set.mp hx).1
    have hyI := (mem_s2Set.mp hy).1
    have haI := hL₁sub ha
    have hbI := hL₂sub hb
    by_cases hux : G.Adj u x
    · exact no_broom6_of_tree_le_five ht5
        (s2_adj_left hx).symm hux.symm huy (s2_adj_left hy) (s2_adj_right hy)
        (fun h => s1_not_adj_I hu hc₁I (hne_ac1 a ha).symm h.symm)
        (fun h => s2_not_adj_I hy hc₁I hc12 (hne_bc1 b hb).symm h.symm)
        (hIind hc₁I hc₂I hc12) (hIind hc₁I hbI (hne_bc1 b hb).symm)
        hnx_y
        (s2_not_adj_I hx hc₂I hc12.symm (hne_ac2 a ha).symm)
        (s2_not_adj_I hx hbI (hne_bc1 b hb) (hne_ab a ha b hb).symm)
        (s1_not_adj_I hu hc₂I (hne_ac2 a ha).symm) (s1_not_adj_I hu hbI (hne_ab a ha b hb).symm)
        (hIind hc₂I hbI (hne_bc2 b hb).symm)
        (I_ne_S hc₁I huI) (I_ne_S hc₁I hyI) hc12 (hne_bc1 b hb).symm
        (s2_ne_s2_of_not_mem hx hy hc12 (hne_bc1 b hb).symm) (S_ne_I hxI hc₂I) (S_ne_I hxI hbI)
        (S_ne_I huI hc₂I) (S_ne_I huI hbI) (hne_bc2 b hb).symm
    · exact no_P6_of_tree_le_five ht5
        (s2_adj_right hy).symm huy.symm (s1_adj hu) (s2_adj_right hx).symm (s2_adj_left hx)
        (fun h => s1_not_adj_I hu hbI (hne_ab a ha b hb).symm h.symm)
        (hIind hbI haI (hne_ab a ha b hb).symm)
        (fun h => s2_not_adj_I hx hbI (hne_bc1 b hb) (hne_ab a ha b hb).symm h.symm)
        (hIind hbI hc₁I (hne_bc1 b hb))
        (s2_not_adj_I hy haI (hne_ac2 a ha) (hne_ab a ha b hb))
        (fun h => hnx_y h.symm) (s2_not_adj_I hy hc₁I hc12 (hne_bc1 b hb).symm)
        hux (s1_not_adj_I hu hc₁I (hne_ac1 a ha).symm) (hIind haI hc₁I (hne_ac1 a ha))
        (I_ne_S hbI huI) (hne_ab a ha b hb).symm (I_ne_S hbI hxI) (hne_bc1 b hb)
        (S_ne_I hyI haI) (s2_ne_s2_of_not_mem hx hy hc12 (hne_bc1 b hb).symm).symm (S_ne_I hyI hc₁I)
        (s2_ne_s1 (hne_ac1 a ha).symm hx hu).symm (S_ne_I huI hc₁I) (hne_ac1 a ha)
  -- 3. `u ∈ S₁(a)` (`a ∈ L₁`) has no edge to `m ∈ S₂(c₁, c₂)` (witness `{m; c₁, y - b, u - a}`).
  have h3 : ∀ a ∈ L₁, ∀ u ∈ s1Set G I a, ∀ m ∈ s2Set G I c₁ c₂, ¬G.Adj u m := by
    intro a ha u hu m hm hum
    obtain ⟨b, hb⟩ := hL₂ne
    obtain ⟨y, hy⟩ := hS₂L₂_ne b hb
    obtain ⟨x, hx⟩ := hS₂L₁_ne a ha
    have hmy := (hP4 a ha x hx m hm b hb y hy).2.2
    have huI := (mem_s1Set.mp hu).1
    have hmI := (mem_s2Set.mp hm).1
    have hyI := (mem_s2Set.mp hy).1
    have haI := hL₁sub ha
    have hbI := hL₂sub hb
    exact no_subdividedClaw6_of_tree_le_five ht5
      (s2_adj_left hm) hmy hum.symm (s2_adj_right hy) (s1_adj hu)
      (fun h => h2 a ha u hu b hb y hy h.symm)
      (fun h => s2_not_adj_I hy hc₁I hc12 (hne_bc1 b hb).symm h.symm)
      (fun h => s1_not_adj_I hu hc₁I (hne_ac1 a ha).symm h.symm)
      (s2_not_adj_I hm hbI (hne_bc1 b hb) (hne_bc2 b hb)) (hIind hc₁I hbI (hne_bc1 b hb).symm)
      (s1_not_adj_I hu hbI (hne_ab a ha b hb).symm)
      (s2_not_adj_I hm haI (hne_ac1 a ha) (hne_ac2 a ha)) (hIind hc₁I haI (hne_ac1 a ha).symm)
      (s2_not_adj_I hy haI (hne_ac2 a ha) (hne_ab a ha b hb)) (hIind hbI haI (hne_ab a ha b hb).symm)
      (I_ne_S hc₁I hyI) (I_ne_S hc₁I huI) (s2_ne_s1 (hne_bc2 b hb).symm hy hu)
      (S_ne_I hmI hbI) (hne_bc1 b hb).symm (S_ne_I huI hbI)
      (S_ne_I hmI haI) (hne_ac1 a ha).symm (S_ne_I hyI haI) (hne_ab a ha b hb).symm
  -- 4. `u ∈ S₁(a)` has no edge to `x' ∈ S₂(c₁, a')` (`a' ≠ a ∈ L₁`).
  have h4 : ∀ a ∈ L₁, ∀ u ∈ s1Set G I a, ∀ a' ∈ L₁, a' ≠ a → ∀ x' ∈ s2Set G I c₁ a', ¬G.Adj u x' := by
    intro a ha u hu a' ha' ha'a x' hx' hux'
    obtain ⟨b, hb⟩ := hL₂ne
    obtain ⟨y, hy⟩ := hS₂L₂_ne b hb
    obtain ⟨m, hm⟩ := hM_ne
    have hF' := hP4 a' ha' x' hx' m hm b hb y hy
    have huI := (mem_s1Set.mp hu).1
    have hx'I := (mem_s2Set.mp hx').1
    have hmI := (mem_s2Set.mp hm).1
    have hyI := (mem_s2Set.mp hy).1
    have haI := hL₁sub ha
    have ha'I := hL₁sub ha'
    exact no_subdividedClaw6_of_tree_le_five ht5
      (s2_adj_right hx') hux'.symm hF'.2.1 (s1_adj hu) hF'.2.2
      (h3 a ha u hu m hm)
      (fun h => s1_not_adj_I hu ha'I ha'a h.symm)
      (fun h => s2_not_adj_I hm ha'I (hne_ac1 a' ha') (hne_ac2 a' ha') h.symm)
      (s2_not_adj_I hx' haI (hne_ac1 a ha) ha'a.symm) (hIind ha'I haI ha'a)
      (s2_not_adj_I hm haI (hne_ac1 a ha) (hne_ac2 a ha))
      hF'.1
      (fun h => s2_not_adj_I hy ha'I (hne_ac2 a' ha') (hne_ab a' ha' b hb) h.symm)
      (h2 a ha u hu b hb y hy)
      (fun h => s2_not_adj_I hy haI (hne_ac2 a ha) (hne_ab a ha b hb) h.symm)
      (I_ne_S ha'I huI) (I_ne_S ha'I hmI) (s2_ne_s1 hc12 hm hu).symm
      (S_ne_I hx'I haI) ha'a (S_ne_I hmI haI)
      (s2_ne_s2_of_not_mem hx' hy hc12 (hne_bc1 b hb).symm) (I_ne_S ha'I hyI)
      (s2_ne_s1 (hne_bc2 b hb).symm hy hu).symm (I_ne_S haI hyI)
  -- 5. `u ∈ S₁(a)` sees every `x ∈ S₂(c₁, a)`.
  have h5 : ∀ a ∈ L₁, ∀ u ∈ s1Set G I a, ∀ x ∈ s2Set G I c₁ a, G.Adj u x := by
    intro a ha u hu x hx
    by_contra hnux
    obtain ⟨b, hb⟩ := hL₂ne
    obtain ⟨y, hy⟩ := hS₂L₂_ne b hb
    obtain ⟨m, hm⟩ := hM_ne
    have hF := hP4 a ha x hx m hm b hb y hy
    have huI := (mem_s1Set.mp hu).1
    have hxI := (mem_s2Set.mp hx).1
    have hmI := (mem_s2Set.mp hm).1
    have hyI := (mem_s2Set.mp hy).1
    have haI := hL₁sub ha
    have hbI := hL₂sub hb
    exact no_P6_of_tree_le_five ht5
      (s1_adj hu) (s2_adj_right hx).symm hF.2.1 hF.2.2 (s2_adj_right hy)
      hnux (h3 a ha u hu m hm) (h2 a ha u hu b hb y hy) (s1_not_adj_I hu hbI (hne_ab a ha b hb).symm)
      (fun h => s2_not_adj_I hm haI (hne_ac1 a ha) (hne_ac2 a ha) h.symm)
      (fun h => s2_not_adj_I hy haI (hne_ac2 a ha) (hne_ab a ha b hb) h.symm)
      (hIind haI hbI (hne_ab a ha b hb))
      hF.1 (s2_not_adj_I hx hbI (hne_bc1 b hb) (hne_ab a ha b hb).symm)
      (s2_not_adj_I hm hbI (hne_bc1 b hb) (hne_bc2 b hb))
      (s2_ne_s1 (hne_ac1 a ha).symm hx hu).symm (s2_ne_s1 hc12 hm hu).symm
      (s2_ne_s1 (hne_bc2 b hb).symm hy hu).symm (S_ne_I huI hbI)
      (I_ne_S haI hmI) (I_ne_S haI hyI) (hne_ab a ha b hb)
      (s2_ne_s2_of_not_mem hx hy hc12 (hne_bc1 b hb).symm) (S_ne_I hxI hbI) (S_ne_I hmI hbI)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Subcase M2-Ia (`Double-Star`)**: reduces via `multipartite_fan_covers` + `k3_module_fan_reduction`. -/
private lemma m2_doubleStar_hasHamiltonianPath {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h3 : 3 ≤ vertexConnectivity G) (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) → HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {c₁ c₂ : α} {L₁ L₂ : Finset α}
    (hc₁I : c₁ ∈ I) (hc₂I : c₂ ∈ I) (hc12 : c₁ ≠ c₂)
    (hL₁sub : L₁ ⊆ I) (hL₂sub : L₂ ⊆ I)
    (hc₁L₁ : c₁ ∉ L₁) (hc₂L₁ : c₂ ∉ L₁) (hc₁L₂ : c₁ ∉ L₂) (hc₂L₂ : c₂ ∉ L₂)
    (hL12_disj : Disjoint L₁ L₂)
    (hI_eq : I = insert c₁ (insert c₂ (L₁ ∪ L₂)))
    (hL₁2 : 2 ≤ L₁.card) (hL₂ne : L₂.Nonempty)
    (hM_ne : (s2Set G I c₁ c₂).Nonempty)
    (hS₂L₁_ne : ∀ a ∈ L₁, (s2Set G I c₁ a).Nonempty)
    (hS₂L₂_ne : ∀ b ∈ L₂, (s2Set G I c₂ b).Nonempty)
    (hH₂_only : ∀ u v : α, (h2Graph G I).Adj u v →
      ({u, v} : Finset α) = {c₁, c₂} ∨
      (∃ a ∈ L₁, ({u, v} : Finset α) = {c₁, a}) ∨
      (∃ b ∈ L₂, ({u, v} : Finset α) = {c₂, b})) :
    HasHamiltonianPath G := by
  classical
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hL₁ne : L₁.Nonempty := Finset.card_pos.mp (by omega)
  have hne_ac1 : ∀ a ∈ L₁, a ≠ c₁ := fun a ha h => hc₁L₁ (h ▸ ha)
  have hne_ac2 : ∀ a ∈ L₁, a ≠ c₂ := fun a ha h => hc₂L₁ (h ▸ ha)
  have hne_bc1 : ∀ b ∈ L₂, b ≠ c₁ := fun b hb h => hc₁L₂ (h ▸ hb)
  have hne_bc2 : ∀ b ∈ L₂, b ≠ c₂ := fun b hb h => hc₂L₂ (h ▸ hb)
  have hne_ab : ∀ a ∈ L₁, ∀ b ∈ L₂, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hL12_disj ha (h.symm ▸ hb)
  have hP4 : ∀ a ∈ L₁, ∀ x ∈ s2Set G I c₁ a, ∀ m ∈ s2Set G I c₁ c₂, ∀ b ∈ L₂, ∀ y ∈ s2Set G I c₂ b,
      ¬G.Adj x y ∧ G.Adj x m ∧ G.Adj m y := fun a ha x hx m hm b hb y hy =>
    m2_p4_forced_edges ht5 hIind (hL₁sub ha) hc₁I hc₂I (hL₂sub hb)
      (hne_ac1 a ha) (hne_ac2 a ha) (hne_ab a ha b hb) hc12 (hne_bc1 b hb).symm (hne_bc2 b hb).symm
      (s2_comm hx) hm hy
  -- Apply `m2_doubleStar_s1_side` in both directions.
  have hLeft := m2_doubleStar_s1_side ht5 hIind hc₁I hc₂I hc12 hL₁sub hL₂sub
    hc₁L₁ hc₂L₁ hc₁L₂ hc₂L₂ hL12_disj hL₁ne hL₂ne hM_ne hS₂L₁_ne hS₂L₂_ne
  have hM_ne' : (s2Set G I c₂ c₁).Nonempty := by
    obtain ⟨m, hm⟩ := hM_ne; exact ⟨m, s2_comm hm⟩
  have hRight := m2_doubleStar_s1_side ht5 hIind hc₂I hc₁I hc12.symm hL₂sub hL₁sub
    hc₂L₂ hc₁L₂ hc₂L₁ hc₁L₁ hL12_disj.symm hL₂ne hL₁ne hM_ne' hS₂L₂_ne hS₂L₁_ne
  -- Classify every `v ∉ I`.
  have hclass : ∀ v : α, v ∉ I →
      (∃ w ∈ I, v ∈ s1Set G I w) ∨ v ∈ s2Set G I c₁ c₂ ∨
      (∃ a ∈ L₁, v ∈ s2Set G I c₁ a) ∨ (∃ b ∈ L₂, v ∈ s2Set G I c₂ b) := by
    intro v hvI
    have h1 := (indepNbhd_card_bounds ht5 hIind hImax hvI).1
    have h2 := hle2 v hvI
    by_cases hc1 : (indepNbhd G I v).card = 1
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
      have hwI := (mem_indepNbhd.mp (hw.symm ▸ Finset.mem_singleton_self w)).1
      exact Or.inl ⟨w, hwI, mem_s1Set.mpr ⟨hvI, hw⟩⟩
    · obtain ⟨p, q, hpq, hMeq⟩ := exists_pair_of_card_eq_two (show (indepNbhd G I v).card = 2 by omega)
      have hpI := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_self p {q})).1
      have hqI := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
      rcases hH₂_only p q ⟨hpI, hqI, hpq, v, hvI, hMeq⟩ with heq | ⟨a, ha, heq⟩ | ⟨b, hb, heq⟩
      · exact Or.inr (Or.inl (mem_s2Set.mpr ⟨hvI, hMeq.trans heq⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨a, ha, mem_s2Set.mpr ⟨hvI, hMeq.trans heq⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨b, hb, mem_s2Set.mpr ⟨hvI, hMeq.trans heq⟩⟩))
  -- 1. Complete multipartite `F` across distinct `a₁ ≠ a₂ ∈ L₁`.
  have hF_cross : ∀ a₁ ∈ L₁, ∀ a₂ ∈ L₁, a₁ ≠ a₂ →
      ∀ x₁ ∈ s2Set G I c₁ a₁, ∀ x₂ ∈ s2Set G I c₁ a₂, G.Adj x₁ x₂ := by
    intro a₁ ha₁ a₂ ha₂ ha12 x₁ hx₁ x₂ hx₂
    by_contra hnx12
    obtain ⟨m, hm⟩ := hM_ne
    obtain ⟨b, hb⟩ := hL₂ne
    obtain ⟨y, hy⟩ := hS₂L₂_ne b hb
    have hF1 := hP4 a₁ ha₁ x₁ hx₁ m hm b hb y hy
    have hF2 := hP4 a₂ ha₂ x₂ hx₂ m hm b hb y hy
    have hmI := (mem_s2Set.mp hm).1
    have hyI := (mem_s2Set.mp hy).1
    have hx₁I := (mem_s2Set.mp hx₁).1
    have hx₂I := (mem_s2Set.mp hx₂).1
    have ha₁I := hL₁sub ha₁
    have ha₂I := hL₁sub ha₂
    exact no_subdividedClaw6_of_tree_le_five ht5
      hF1.2.2 hF1.2.1.symm hF2.2.1.symm (s2_adj_right hx₁) (s2_adj_right hx₂)
      hnx12 (fun h => hF1.1 h.symm) (fun h => hF2.1 h.symm)
      (s2_not_adj_I hm ha₁I (hne_ac1 a₁ ha₁) (hne_ac2 a₁ ha₁))
      (s2_not_adj_I hy ha₁I (hne_ac2 a₁ ha₁) (hne_ab a₁ ha₁ b hb))
      (s2_not_adj_I hx₂ ha₁I (hne_ac1 a₁ ha₁) ha12)
      (s2_not_adj_I hm ha₂I (hne_ac1 a₂ ha₂) (hne_ac2 a₂ ha₂))
      (s2_not_adj_I hy ha₂I (hne_ac2 a₂ ha₂) (hne_ab a₂ ha₂ b hb))
      (s2_not_adj_I hx₁ ha₂I (hne_ac1 a₂ ha₂) ha12.symm) (hIind ha₁I ha₂I ha12)
      (s2_ne_s2_of_not_mem hx₁ hy hc12 (hne_bc1 b hb).symm).symm
      (s2_ne_s2_of_not_mem hx₂ hy hc12 (hne_bc1 b hb).symm).symm
      (s2_ne_s2_of_not_mem (s2_comm hx₁) hx₂ (hne_ac1 a₁ ha₁) ha12)
      (S_ne_I hmI ha₁I) (S_ne_I hyI ha₁I) (S_ne_I hx₂I ha₁I)
      (S_ne_I hmI ha₂I) (S_ne_I hyI ha₂I) (S_ne_I hx₁I ha₂I) ha12
  -- 2. `α(S₂(c₁, a)) ≤ 2` for every `a ∈ L₁`.
  have hα_Fb : ∀ a ∈ L₁, ∀ J : Finset α, J ⊆ s2Set G I c₁ a → G.IsIndepSet (J : Set α) → J.card ≤ 2 := by
    intro a ha J hJsub hJind
    by_contra hgt
    obtain ⟨m, hm⟩ := hM_ne
    obtain ⟨b, hb⟩ := hL₂ne
    obtain ⟨y, hy⟩ := hS₂L₂_ne b hb
    have hmI := (mem_s2Set.mp hm).1
    have hyI := (mem_s2Set.mp hy).1
    have hbI := hL₂sub hb
    have hmy := (hP4 a ha (hS₂L₁_ne a ha).choose (hS₂L₁_ne a ha).choose_spec m hm b hb y hy).2.2
    have hy_notJ : y ∉ J := fun hyJ =>
      s2_ne_s2_of_not_mem (hJsub hyJ) hy hc12 (hne_bc1 b hb).symm rfl
    have hstar : (G.induce ((insert m (insert y J) : Finset α) : Set α)).IsTree :=
      isTree_induce_star m (insert y J) (fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hzJ
        · exact hmy
        · exact (hP4 a ha z (hJsub hzJ) m hm b hb y hy).2.1.symm) (fun z₁ hz₁ z₂ hz₂ hne hadj => by
        simp only [Finset.mem_coe, Finset.mem_insert] at hz₁ hz₂
        rcases hz₁ with hz1y | hz₁J <;> rcases hz₂ with hz2y | hz₂J
        · exact hne (hz1y.trans hz2y.symm)
        · subst z₁; exact (hP4 a ha z₂ (hJsub hz₂J) m hm b hb y hy).1 hadj.symm
        · subst z₂; exact (hP4 a ha z₁ (hJsub hz₁J) m hm b hb y hy).1 hadj
        · exact hJind hz₁J hz₂J hne hadj)
    have hb_not : b ∉ insert m (insert y J) := by
      simp only [Finset.mem_insert]
      rintro (rfl | rfl | hbJ)
      · exact hmI hbI
      · exact hyI hbI
      · exact (mem_s2Set.mp (hJsub hbJ)).1 hbI
    have hT6 := isTree_induce_insert_of_unique_adj hstar hb_not
      (Finset.mem_insert_of_mem (Finset.mem_insert_self y J)) (s2_adj_right hy).symm (fun w hw hbw => by
      simp only [Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hwJ
      · exact (s2_not_adj_I hm hbI (hne_bc1 b hb) (hne_bc2 b hb) hbw.symm).elim
      · rfl
      · exact (s2_not_adj_I (hJsub hwJ) hbI (hne_bc1 b hb) (hne_ab a ha b hb).symm hbw.symm).elim)
    have hm_not : m ∉ insert y J := by
      simp only [Finset.mem_insert]
      rintro (rfl | hmJ)
      · exact (s2_ne_s2_of_not_mem hm hy hc12 (hne_bc1 b hb).symm) rfl
      · exact (s2_ne_s2_of_not_mem (s2_comm hm) (hJsub hmJ) hc12.symm (hne_ac2 a ha).symm) rfl
    have hle := card_le_largestInducedTreeSize hT6
    rw [Finset.card_insert_of_notMem hb_not, Finset.card_insert_of_notMem hm_not,
      Finset.card_insert_of_notMem hy_notJ] at hle
    omega
  -- 3. `S₁(a)` (`a ∈ L₁`) has NO edge to `S₁(w)` for any `w ∈ I, w ≠ a`.
  have hS1a_not_S1w : ∀ a ∈ L₁, ∀ u ∈ s1Set G I a, ∀ w ∈ I, w ≠ a → ∀ v ∈ s1Set G I w, ¬G.Adj u v := by
    intro a ha u hu w hwI hwa v hv huv
    obtain ⟨m, hm⟩ := hM_ne
    obtain ⟨x, hx⟩ := hS₂L₁_ne a ha
    obtain ⟨b₀, hb₀⟩ := hL₂ne
    obtain ⟨y₀, hy₀⟩ := hS₂L₂_ne b₀ hb₀
    have hF0 := hP4 a ha x hx m hm b₀ hb₀ y₀ hy₀
    have huI := (mem_s1Set.mp hu).1
    have hvI := (mem_s1Set.mp hv).1
    have hxI := (mem_s2Set.mp hx).1
    have hmI := (mem_s2Set.mp hm).1
    have hy₀I := (mem_s2Set.mp hy₀).1
    have haI := hL₁sub ha
    have hb₀I := hL₂sub hb₀
    rw [hI_eq] at hwI
    simp only [Finset.mem_insert, Finset.mem_union] at hwI
    rcases hwI with rfl | rfl | hwL1 | hwL2
    · -- `w = c₁`
      by_cases hvm : G.Adj v m
      · exact no_P6_of_tree_le_five ht5
          (s1_adj hu).symm huv hvm hF0.2.2 (s2_adj_right hy₀)
          (fun h => s1_not_adj_I hv haI (hne_ac1 a ha) h.symm)
          (fun h => s2_not_adj_I hm haI (hne_ac1 a ha) (hne_ac2 a ha) h.symm)
          (fun h => s2_not_adj_I hy₀ haI (hne_ac2 a ha) (hne_ab a ha b₀ hb₀) h.symm)
          (hIind haI hb₀I (hne_ab a ha b₀ hb₀))
          (hLeft.2.2.1 a ha u hu m hm) (hLeft.2.1 a ha u hu b₀ hb₀ y₀ hy₀)
          (s1_not_adj_I hu hb₀I (hne_ab a ha b₀ hb₀).symm)
          (hLeft.1 v hv b₀ hb₀ y₀ hy₀) (s1_not_adj_I hv hb₀I (hne_bc1 b₀ hb₀))
          (s2_not_adj_I hm hb₀I (hne_bc1 b₀ hb₀) (hne_bc2 b₀ hb₀))
          (I_ne_S haI hvI) (I_ne_S haI hmI) (I_ne_S haI hy₀I) (hne_ab a ha b₀ hb₀)
          (s2_ne_s1 hc12 hm hu).symm (s2_ne_s1 (hne_bc2 b₀ hb₀).symm hy₀ hu).symm (S_ne_I huI hb₀I)
          (s2_ne_s1 (hne_bc2 b₀ hb₀).symm hy₀ hv).symm (S_ne_I hvI hb₀I) (S_ne_I hmI hb₀I)
      · exact no_P6_of_tree_le_five ht5
          (s1_adj hu).symm huv (s1_adj hv) (s2_adj_left hm).symm hF0.2.2
          (fun h => s1_not_adj_I hv haI (hne_ac1 a ha) h.symm)
          (hIind haI hc₁I (hne_ac1 a ha))
          (fun h => s2_not_adj_I hm haI (hne_ac1 a ha) (hne_ac2 a ha) h.symm)
          (fun h => s2_not_adj_I hy₀ haI (hne_ac2 a ha) (hne_ab a ha b₀ hb₀) h.symm)
          (s1_not_adj_I hu hc₁I (hne_ac1 a ha).symm) (hLeft.2.2.1 a ha u hu m hm)
          (hLeft.2.1 a ha u hu b₀ hb₀ y₀ hy₀)
          hvm (hLeft.1 v hv b₀ hb₀ y₀ hy₀)
          (fun h => s2_not_adj_I hy₀ hc₁I hc12 (hne_bc1 b₀ hb₀).symm h.symm)
          (I_ne_S haI hvI) (hne_ac1 a ha) (I_ne_S haI hmI) (I_ne_S haI hy₀I)
          (S_ne_I huI hc₁I) (s2_ne_s1 hc12 hm hu).symm (s2_ne_s1 (hne_bc2 b₀ hb₀).symm hy₀ hu).symm
          (s2_ne_s1 hc12 hm hv).symm (s2_ne_s1 (hne_bc2 b₀ hb₀).symm hy₀ hv).symm (I_ne_S hc₁I hy₀I)
    · -- `w = c₂`
      by_cases hvy : G.Adj v y₀
      · exact no_P6_of_tree_le_five ht5
          (s2_adj_left hx).symm (hLeft.2.2.2.2 a ha u hu x hx).symm huv hvy (s2_adj_right hy₀)
          (fun h => s1_not_adj_I hu hc₁I (hne_ac1 a ha).symm h.symm)
          (fun h => s1_not_adj_I hv hc₁I hc12 h.symm)
          (fun h => s2_not_adj_I hy₀ hc₁I hc12 (hne_bc1 b₀ hb₀).symm h.symm)
          (hIind hc₁I hb₀I (hne_bc1 b₀ hb₀).symm)
          (fun h => hRight.1 v hv a ha x hx h.symm) hF0.1
          (s2_not_adj_I hx hb₀I (hne_bc1 b₀ hb₀) (hne_ab a ha b₀ hb₀).symm)
          (hLeft.2.1 a ha u hu b₀ hb₀ y₀ hy₀) (s1_not_adj_I hu hb₀I (hne_ab a ha b₀ hb₀).symm)
          (s1_not_adj_I hv hb₀I (hne_bc2 b₀ hb₀))
          (I_ne_S hc₁I huI) (I_ne_S hc₁I hvI) (I_ne_S hc₁I hy₀I) (hne_bc1 b₀ hb₀).symm
          (s2_ne_s1 (hne_ac1 a ha).symm hx hv) (s2_ne_s2_of_not_mem hx hy₀ hc12 (hne_bc1 b₀ hb₀).symm)
          (S_ne_I hxI hb₀I) (s2_ne_s1 (hne_bc2 b₀ hb₀).symm hy₀ hu).symm (S_ne_I huI hb₀I) (S_ne_I hvI hb₀I)
      · exact no_P6_of_tree_le_five ht5
          (s1_adj hu).symm huv (s1_adj hv) (s2_adj_left hy₀).symm (s2_adj_right hy₀)
          (fun h => s1_not_adj_I hv haI (hne_ac2 a ha) h.symm)
          (hIind haI hc₂I (hne_ac2 a ha))
          (fun h => s2_not_adj_I hy₀ haI (hne_ac2 a ha) (hne_ab a ha b₀ hb₀) h.symm)
          (hIind haI hb₀I (hne_ab a ha b₀ hb₀))
          (s1_not_adj_I hu hc₂I (hne_ac2 a ha).symm) (hLeft.2.1 a ha u hu b₀ hb₀ y₀ hy₀)
          (s1_not_adj_I hu hb₀I (hne_ab a ha b₀ hb₀).symm)
          hvy (s1_not_adj_I hv hb₀I (hne_bc2 b₀ hb₀)) (hIind hc₂I hb₀I (hne_bc2 b₀ hb₀).symm)
          (I_ne_S haI hvI) (hne_ac2 a ha) (I_ne_S haI hy₀I) (hne_ab a ha b₀ hb₀)
          (S_ne_I huI hc₂I) (s2_ne_s1 (hne_bc2 b₀ hb₀).symm hy₀ hu).symm (S_ne_I huI hb₀I)
          (s2_ne_s1 (hne_bc2 b₀ hb₀).symm hy₀ hv).symm (S_ne_I hvI hb₀I) (hne_bc2 b₀ hb₀).symm
    · -- `w ∈ L₁ \ {a}`
      exact no_P6_of_tree_le_five ht5
        (s1_adj hv).symm huv.symm (hLeft.2.2.2.2 a ha u hu x hx) hF0.2.1 hF0.2.2
        (fun h => s1_not_adj_I hu (hL₁sub hwL1) hwa h.symm)
        (fun h => s2_not_adj_I hx (hL₁sub hwL1) (hne_ac1 w hwL1) hwa h.symm)
        (fun h => s2_not_adj_I hm (hL₁sub hwL1) (hne_ac1 w hwL1) (hne_ac2 w hwL1) h.symm)
        (fun h => s2_not_adj_I hy₀ (hL₁sub hwL1) (hne_ac2 w hwL1) (hne_ab w hwL1 b₀ hb₀) h.symm)
        (hLeft.2.2.2.1 w hwL1 v hv a ha hwa.symm x hx)
        (hLeft.2.2.1 w hwL1 v hv m hm) (hLeft.2.1 w hwL1 v hv b₀ hb₀ y₀ hy₀)
        (hLeft.2.2.1 a ha u hu m hm) (hLeft.2.1 a ha u hu b₀ hb₀ y₀ hy₀) hF0.1
        (I_ne_S (hL₁sub hwL1) huI) (I_ne_S (hL₁sub hwL1) hxI) (I_ne_S (hL₁sub hwL1) hmI)
        (I_ne_S (hL₁sub hwL1) hy₀I)
        (s2_ne_s1 (hne_ac1 a ha).symm hx hv).symm (s2_ne_s1 hc12 hm hv).symm
        (s2_ne_s1 (hne_bc2 b₀ hb₀).symm hy₀ hv).symm
        (s2_ne_s1 hc12 hm hu).symm (s2_ne_s1 (hne_bc2 b₀ hb₀).symm hy₀ hu).symm
        (s2_ne_s2_of_not_mem hx hy₀ hc12 (hne_bc1 b₀ hb₀).symm)
    · -- `w ∈ L₂`
      obtain ⟨yw, hyw⟩ := hS₂L₂_ne w hwL2
      have hFw := hP4 a ha x hx m hm w hwL2 yw hyw
      have hywI := (mem_s2Set.mp hyw).1
      exact no_P6_of_tree_le_five ht5
        (s2_adj_left hx).symm (hLeft.2.2.2.2 a ha u hu x hx).symm huv
        (hRight.2.2.2.2 w hwL2 v hv yw hyw) (s2_adj_left hyw)
        (fun h => s1_not_adj_I hu hc₁I (hne_ac1 a ha).symm h.symm)
        (fun h => s1_not_adj_I hv hc₁I (hne_bc1 w hwL2).symm h.symm)
        (fun h => s2_not_adj_I hyw hc₁I hc12 (hne_bc1 w hwL2).symm h.symm)
        (hIind hc₁I hc₂I hc12)
        (fun h => hRight.2.1 w hwL2 v hv a ha x hx h.symm) hFw.1
        (s2_not_adj_I hx hc₂I hc12.symm (hne_ac2 a ha).symm)
        (hLeft.2.1 a ha u hu w hwL2 yw hyw) (s1_not_adj_I hu hc₂I (hne_ac2 a ha).symm)
        (s1_not_adj_I hv hc₂I (hne_bc2 w hwL2).symm)
        (I_ne_S hc₁I huI) (I_ne_S hc₁I hvI) (I_ne_S hc₁I hywI) hc12
        (s2_ne_s1 (hne_ac1 a ha).symm hx hv) (s2_ne_s2_of_not_mem hx hyw hc12 (hne_bc1 w hwL2).symm)
        (S_ne_I hxI hc₂I) (s2_ne_s1 (hne_bc2 w hwL2).symm hyw hu).symm (S_ne_I huI hc₂I) (S_ne_I hvI hc₂I)
  -- 4. Define the fan blocks `(V_b a, F_b a)` for `a ∈ L₁`, `F`, `F_all`, `H_A`.
  let F_b (a : α) : Finset α := s2Set G I c₁ a
  let K_b (a : α) : Finset α := insert a (s1Set G I a)
  let V_b (a : α) : Finset α := F_b a ∪ K_b a
  let F : Finset α := L₁.biUnion F_b
  let F_all : Finset α := L₁.biUnion V_b
  let H_A : Finset α := Finset.univ \ F_all
  -- Every `a ∈ L₁` has `K_b a` isolated behind `F_b a`, so `3 ≤ (F_b a).card`!
  have hKb_isol : ∀ a ∈ L₁, ∀ u ∈ K_b a, ∀ w : α, G.Adj u w → w ∈ K_b a ∨ w ∈ F_b a := by
    intro a ha u hu w huw
    rcases Finset.mem_insert.mp hu with hua | huS
    · subst u
      have hwI : w ∉ I := fun h => hIind (hL₁sub ha) h huw.ne huw
      rcases hclass w hwI with ⟨q, hqI, hwS⟩ | hwM | ⟨a', ha', hwa'⟩ | ⟨b, hb, hwb⟩
      · by_cases hqa : q = a
        · exact Or.inl (Finset.mem_insert_of_mem (hqa ▸ hwS))
        · exact (s1_not_adj_I hwS (hL₁sub ha) (Ne.symm hqa) huw.symm).elim
      · exact (s2_not_adj_I hwM (hL₁sub ha) (hne_ac1 a ha) (hne_ac2 a ha) huw.symm).elim
      · by_cases ha'a : a' = a
        · exact Or.inr (ha'a ▸ hwa')
        · exact (s2_not_adj_I hwa' (hL₁sub ha) (hne_ac1 a ha) (Ne.symm ha'a) huw.symm).elim
      · exact (s2_not_adj_I hwb (hL₁sub ha) (hne_ac2 a ha) (hne_ab a ha b hb) huw.symm).elim
    · by_cases hwI : w ∈ I
      · by_cases hwa : w = a
        · subst hwa; exact Or.inl (Finset.mem_insert_self w _)
        · exact (s1_not_adj_I huS hwI hwa huw).elim
      · rcases hclass w hwI with ⟨q, hqI, hwS⟩ | hwM | ⟨a', ha', hwa'⟩ | ⟨b, hb, hwb⟩
        · by_cases hqa : q = a
          · exact Or.inl (Finset.mem_insert_of_mem (hqa ▸ hwS))
          · exact (hS1a_not_S1w a ha u huS q hqI hqa w hwS huw).elim
        · exact (hLeft.2.2.1 a ha u huS w hwM huw).elim
        · by_cases ha'a : a' = a
          · exact Or.inr (ha'a ▸ hwa')
          · exact (hLeft.2.2.2.1 a ha u huS a' ha' ha'a w hwa' huw).elim
        · exact (hLeft.2.1 a ha u huS b hb w hwb huw).elim
  have hFb_ge3 : ∀ a ∈ L₁, 3 ≤ (F_b a).card := by
    intro a ha
    refine card_ge_three_of_isolated_block h3 (K := K_b a) (F := F_b a) (a₀ := c₂)
      ⟨a, Finset.mem_insert_self a _⟩ ?_ ?_ ?_ (hKb_isol a ha)
    · intro hm; rcases Finset.mem_insert.mp hm with h | h
      · exact hne_ac2 a ha h.symm
      · exact (mem_s1Set.mp h).1 hc₂I
    · intro hm; exact (mem_s2Set.mp hm).1 hc₂I
    · rw [Finset.disjoint_left]
      intro z hzK hzF
      rcases Finset.mem_insert.mp hzK with rfl | hzS
      · exact (mem_s2Set.mp hzF).1 (hL₁sub ha)
      · exact s2_ne_s1 (hne_ac1 a ha).symm hzF hzS rfl
  -- 5. Exact module `F` w.r.t. `H_A`.
  have hmod : ∀ v ∈ H_A, (∀ y ∈ F, G.Adj v y) ∨ (∀ y ∈ F_all, ¬G.Adj v y) := by
    intro v hvHA
    have hv_notFall : v ∉ F_all := (Finset.mem_sdiff.mp hvHA).2
    have hno_Kb : ∀ a ∈ L₁, ∀ y ∈ K_b a, ¬G.Adj v y := fun a ha y hy hvy => by
      rcases hKb_isol a ha y hy v hvy.symm with hvK | hvF
      · exact hv_notFall (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_union_right _ hvK⟩)
      · exact hv_notFall (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_union_left _ hvF⟩)
    by_cases hvI : v ∈ I
    · by_cases hvc1 : v = c₁
      · subst hvc1
        left; intro y hy
        obtain ⟨a, _, hyF⟩ := Finset.mem_biUnion.mp hy
        exact (s2_adj_left hyF).symm
      · right; intro y hy hvy
        obtain ⟨a, ha, hyV⟩ := Finset.mem_biUnion.mp hy
        rcases Finset.mem_union.mp hyV with hyF | hyK
        · have hva : v ≠ a := fun h => by
            subst h
            exact hv_notFall (Finset.mem_biUnion.mpr ⟨v, ha, Finset.mem_union_right _ (Finset.mem_insert_self v _)⟩)
          exact s2_not_adj_I hyF hvI hvc1 hva hvy.symm
        · exact hno_Kb a ha y hyK hvy
    · rcases hclass v hvI with ⟨w, hwI, hvS⟩ | hvM | ⟨a, ha, hva⟩ | ⟨b, hb, hvb⟩
      · by_cases hwc1 : w = c₁
        · have hvS1 : v ∈ s1Set G I c₁ := hwc1 ▸ hvS
          by_cases hhit : ∃ x₁ ∈ F, G.Adj v x₁
          · left
            obtain ⟨x₁, hx₁F, hvx₁⟩ := hhit
            obtain ⟨a₁, ha₁, hx₁⟩ := Finset.mem_biUnion.mp hx₁F
            intro x₂ hx₂F
            obtain ⟨a₂, ha₂, hx₂⟩ := Finset.mem_biUnion.mp hx₂F
            by_contra hnvx₂
            obtain ⟨m, hm⟩ := hM_ne
            obtain ⟨b, hb⟩ := hL₂ne
            obtain ⟨y, hy⟩ := hS₂L₂_ne b hb
            have hF1 := hP4 a₁ ha₁ x₁ hx₁ m hm b hb y hy
            have hF2 := hP4 a₂ ha₂ x₂ hx₂ m hm b hb y hy
            have hmI := (mem_s2Set.mp hm).1
            have hyI := (mem_s2Set.mp hy).1
            have hx₁I := (mem_s2Set.mp hx₁).1
            have hx₂I := (mem_s2Set.mp hx₂).1
            have ha₁I := hL₁sub ha₁
            have ha₂I := hL₁sub ha₂
            have hbI := hL₂sub hb
            by_cases hvm : G.Adj v m
            · exact no_subdividedClaw6_of_tree_le_five ht5
                hvm.symm hF2.2.2 hF2.2.1.symm (s2_adj_right hy) (s2_adj_right hx₂)
                (fun h => hF2.1 h.symm)
                (hLeft.1 v hvS1 b hb y hy) hnvx₂
                (s2_not_adj_I hm hbI (hne_bc1 b hb) (hne_bc2 b hb))
                (s1_not_adj_I hvS1 hbI (hne_bc1 b hb))
                (s2_not_adj_I hx₂ hbI (hne_bc1 b hb) (hne_ab a₂ ha₂ b hb).symm)
                (s2_not_adj_I hm ha₂I (hne_ac1 a₂ ha₂) (hne_ac2 a₂ ha₂))
                (s1_not_adj_I hvS1 ha₂I (hne_ac1 a₂ ha₂))
                (s2_not_adj_I hy ha₂I (hne_ac2 a₂ ha₂) (hne_ab a₂ ha₂ b hb))
                (hIind hbI ha₂I (hne_ab a₂ ha₂ b hb).symm)
                (s2_ne_s1 (hne_bc2 b hb).symm hy hvS1).symm
                (s2_ne_s1 (hne_ac1 a₂ ha₂).symm hx₂ hvS1).symm
                (s2_ne_s2_of_not_mem hx₂ hy hc12 (hne_bc1 b hb).symm).symm
                (S_ne_I hmI hbI) (S_ne_I hvI hbI) (S_ne_I hx₂I hbI)
                (S_ne_I hmI ha₂I) (S_ne_I hvI ha₂I) (S_ne_I hyI ha₂I) (hne_ab a₂ ha₂ b hb).symm
            · exact no_broom6_of_tree_le_five ht5
                (s2_adj_right hy).symm hF1.2.2.symm hF1.2.1.symm (s2_adj_right hx₁) hvx₁.symm
                (fun h => s2_not_adj_I hm hbI (hne_bc1 b hb) (hne_bc2 b hb) h.symm)
                (fun h => s2_not_adj_I hx₁ hbI (hne_bc1 b hb) (hne_ab a₁ ha₁ b hb).symm h.symm)
                (hIind hbI ha₁I (hne_ab a₁ ha₁ b hb).symm)
                (fun h => s1_not_adj_I hvS1 hbI (hne_bc1 b hb) h.symm)
                (fun h => hF1.1 h.symm)
                (s2_not_adj_I hy ha₁I (hne_ac2 a₁ ha₁) (hne_ab a₁ ha₁ b hb))
                (fun h => hLeft.1 v hvS1 b hb y hy h.symm)
                (s2_not_adj_I hm ha₁I (hne_ac1 a₁ ha₁) (hne_ac2 a₁ ha₁))
                (fun h => hvm h.symm)
                (fun h => s1_not_adj_I hvS1 ha₁I (hne_ac1 a₁ ha₁) h.symm)
                (I_ne_S hbI hmI) (I_ne_S hbI hx₁I) (hne_ab a₁ ha₁ b hb).symm (I_ne_S hbI hvI)
                (s2_ne_s2_of_not_mem hx₁ hy hc12 (hne_bc1 b hb).symm).symm (S_ne_I hyI ha₁I)
                (s2_ne_s1 (hne_bc2 b hb).symm hy hvS1)
                (S_ne_I hmI ha₁I) (s2_ne_s1 hc12 hm hvS1) (I_ne_S ha₁I hvI)
          · right; push Not at hhit
            intro y hy hvy
            obtain ⟨a, ha, hyV⟩ := Finset.mem_biUnion.mp hy
            rcases Finset.mem_union.mp hyV with hyF | hyK
            · exact hhit y (Finset.mem_biUnion.mpr ⟨a, ha, hyF⟩) hvy
            · exact hno_Kb a ha y hyK hvy
        · right; intro y hy hvy
          obtain ⟨a, ha, hyV⟩ := Finset.mem_biUnion.mp hy
          rcases Finset.mem_union.mp hyV with hyF | hyK
          · rw [hI_eq] at hwI
            simp only [Finset.mem_insert, Finset.mem_union] at hwI
            rcases hwI with rfl | rfl | hwL1 | hwL2
            · exact hwc1 rfl
            · exact hRight.1 v hvS a ha y hyF hvy
            · exact hv_notFall (Finset.mem_biUnion.mpr ⟨w, hwL1,
                Finset.mem_union_right _ (Finset.mem_insert_of_mem hvS)⟩)
            · exact hRight.2.1 w hwL2 v hvS a ha y hyF hvy
          · exact hno_Kb a ha y hyK hvy
      · left; intro y hy
        obtain ⟨a, ha, hyF⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨b, hb⟩ := hL₂ne
        obtain ⟨y₀, hy₀⟩ := hS₂L₂_ne b hb
        exact (hP4 a ha y hyF v hvM b hb y₀ hy₀).2.1.symm
      · exact (hv_notFall (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_union_left _ hva⟩)).elim
      · right; intro y hy hvy
        obtain ⟨a, ha, hyV⟩ := Finset.mem_biUnion.mp hy
        rcases Finset.mem_union.mp hyV with hyF | hyK
        · obtain ⟨m, hm⟩ := hM_ne
          exact (hP4 a ha y hyF m hm b hb v hvb).1 hvy.symm
        · exact hno_Kb a ha y hyK hvy
  -- 6. `H_A` is connected, `|H_A| ≥ 2`, `|F_all| ≥ 3`.
  have hc₁_notFall : c₁ ∉ F_all := fun h => by
    obtain ⟨a, ha, hV⟩ := Finset.mem_biUnion.mp h
    rcases Finset.mem_union.mp hV with hF | hK
    · exact (mem_s2Set.mp hF).1 hc₁I
    · rcases Finset.mem_insert.mp hK with h1 | h2
      · exact hne_ac1 a ha h1.symm
      · exact (mem_s1Set.mp h2).1 hc₁I
  have hc₂_notFall : c₂ ∉ F_all := fun h => by
    obtain ⟨a, ha, hV⟩ := Finset.mem_biUnion.mp h
    rcases Finset.mem_union.mp hV with hF | hK
    · exact (mem_s2Set.mp hF).1 hc₂I
    · rcases Finset.mem_insert.mp hK with h1 | h2
      · exact hne_ac2 a ha h1.symm
      · exact (mem_s1Set.mp h2).1 hc₂I
  have hc₁HA : c₁ ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc₁_notFall⟩
  have hc₂HA : c₂ ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc₂_notFall⟩
  have hHA2 : 2 ≤ H_A.card := by
    have hsub : ({c₁, c₂} : Finset α) ⊆ H_A := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact (by rw [Finset.card_pair hc12] : 2 ≤ ({c₁, c₂} : Finset α).card).trans (Finset.card_le_card hsub)
  have hFall3 : 3 ≤ F_all.card := by
    obtain ⟨a₀, ha₀⟩ := hL₁ne
    have hsub : F_b a₀ ⊆ F_all := fun z hz => Finset.mem_biUnion.mpr ⟨a₀, ha₀, Finset.mem_union_left _ hz⟩
    exact (hFb_ge3 a₀ ha₀).trans (Finset.card_le_card hsub)
  have hHA_conn : (G.induce (H_A : Set α)).Connected := by
    have : Nonempty ↥(H_A : Set α) := ⟨⟨c₁, hc₁HA⟩⟩
    obtain ⟨m₀, hm₀⟩ := hM_ne
    have hm₀HA : m₀ ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      obtain ⟨a, ha, hV⟩ := Finset.mem_biUnion.mp h
      rcases Finset.mem_union.mp hV with hF | hK
      · exact s2_ne_s2_of_not_mem (s2_comm hm₀) hF hc12.symm (hne_ac2 a ha).symm rfl
      · rcases Finset.mem_insert.mp hK with h1 | h2
        · exact (mem_s2Set.mp hm₀).1 (h1.symm ▸ hL₁sub ha)
        · exact s2_ne_s1 hc12 hm₀ h2 rfl⟩
    have hc2_to_c1 : (G.induce (H_A : Set α)).Reachable ⟨c₂, hc₂HA⟩ ⟨c₁, hc₁HA⟩ :=
      (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨c₂, hc₂HA⟩ ⟨m₀, hm₀HA⟩ from
        (s2_adj_right hm₀).symm)).trans
      (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨m₀, hm₀HA⟩ ⟨c₁, hc₁HA⟩ from
        s2_adj_left (G := G) hm₀))
    have hreach : ∀ z : ↥(H_A : Set α), (G.induce (H_A : Set α)).Reachable z ⟨c₁, hc₁HA⟩ := by
      rintro ⟨z, hzHA⟩
      have hz_notFall := (Finset.mem_sdiff.mp hzHA).2
      by_cases hzI : z ∈ I
      · rw [hI_eq] at hzI
        simp only [Finset.mem_insert, Finset.mem_union] at hzI
        rcases hzI with rfl | rfl | hzL1 | hzL2
        · exact SimpleGraph.Reachable.refl _
        · exact hc2_to_c1
        · exact (hz_notFall (Finset.mem_biUnion.mpr ⟨z, hzL1, Finset.mem_union_right _ (Finset.mem_insert_self z _)⟩)).elim
        · obtain ⟨y, hy⟩ := hS₂L₂_ne z hzL2
          have hyHA : y ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            obtain ⟨a, ha, hV⟩ := Finset.mem_biUnion.mp h
            rcases Finset.mem_union.mp hV with hF | hK
            · exact s2_ne_s2_of_not_mem hF hy hc12 (hne_bc1 z hzL2).symm rfl
            · rcases Finset.mem_insert.mp hK with h1 | h2
              · exact (mem_s2Set.mp hy).1 (h1.symm ▸ hL₁sub ha)
              · exact s2_ne_s1 (hne_bc2 z hzL2).symm hy h2 rfl⟩
          exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨y, hyHA⟩ from
              (s2_adj_right hy).symm)).trans
            ((SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨y, hyHA⟩ ⟨c₂, hc₂HA⟩ from
              s2_adj_left (G := G) hy)).trans hc2_to_c1)
      · rcases hclass z hzI with ⟨w, hwI, hzS⟩ | hzM | ⟨a, ha, hza⟩ | ⟨b, hb, hzb⟩
        · have hwHA : w ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            obtain ⟨a, ha, hV⟩ := Finset.mem_biUnion.mp h
            rcases Finset.mem_union.mp hV with hF | hK
            · exact (mem_s2Set.mp hF).1 hwI
            · rcases Finset.mem_insert.mp hK with rfl | h2
              · exact hz_notFall (Finset.mem_biUnion.mpr ⟨w, ha, Finset.mem_union_right _ (Finset.mem_insert_of_mem hzS)⟩)
              · exact (mem_s1Set.mp h2).1 hwI⟩
          have hw_reach : (G.induce (H_A : Set α)).Reachable ⟨w, hwHA⟩ ⟨c₁, hc₁HA⟩ := by
            rw [hI_eq] at hwI
            simp only [Finset.mem_insert, Finset.mem_union] at hwI
            rcases hwI with rfl | rfl | hwL1 | hwL2
            · exact SimpleGraph.Reachable.refl _
            · exact hc2_to_c1
            · exact ((Finset.mem_sdiff.mp hwHA).2 (Finset.mem_biUnion.mpr ⟨w, hwL1,
                Finset.mem_union_right _ (Finset.mem_insert_self w _)⟩)).elim
            · obtain ⟨y, hy⟩ := hS₂L₂_ne w hwL2
              have hyHA : y ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                obtain ⟨a, ha, hV⟩ := Finset.mem_biUnion.mp h
                rcases Finset.mem_union.mp hV with hF | hK
                · exact s2_ne_s2_of_not_mem hF hy hc12 (hne_bc1 w hwL2).symm rfl
                · rcases Finset.mem_insert.mp hK with h1 | h2
                  · exact (mem_s2Set.mp hy).1 (h1.symm ▸ hL₁sub ha)
                  · exact s2_ne_s1 (hne_bc2 w hwL2).symm hy h2 rfl⟩
              exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨w, hwHA⟩ ⟨y, hyHA⟩ from
                  (s2_adj_right hy).symm)).trans
                ((SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨y, hyHA⟩ ⟨c₂, hc₂HA⟩ from
                  s2_adj_left (G := G) hy)).trans hc2_to_c1)
          exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨w, hwHA⟩ from
            s1_adj (G := G) hzS)).trans hw_reach
        · exact SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨c₁, hc₁HA⟩ from
            s2_adj_left (G := G) hzM)
        · exact (hz_notFall (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_union_left _ hza⟩)).elim
        · exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨c₂, hc₂HA⟩ from
            s2_adj_left (G := G) hzb)).trans hc2_to_c1
    exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
  -- 7. Build 1-path & 2-path covers via `multipartite_fan_covers` + `k3_module_fan_reduction`.
  have hVb_disj : ∀ a₁ ∈ L₁, ∀ a₂ ∈ L₁, a₁ ≠ a₂ → Disjoint (V_b a₁) (V_b a₂) := by
    intro a₁ ha₁ a₂ ha₂ ha12
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_union.mp hz1 with hF1 | hK1 <;> rcases Finset.mem_union.mp hz2 with hF2 | hK2
    · exact s2_ne_s2_of_not_mem (s2_comm hF1) hF2 (hne_ac1 a₁ ha₁) ha12 rfl
    · rcases Finset.mem_insert.mp hK2 with rfl | hS2
      · exact (mem_s2Set.mp hF1).1 (hL₁sub ha₂)
      · exact s2_ne_s1 (hne_ac1 a₁ ha₁).symm hF1 hS2 rfl
    · rcases Finset.mem_insert.mp hK1 with rfl | hS1
      · exact (mem_s2Set.mp hF2).1 (hL₁sub ha₁)
      · exact s2_ne_s1 (hne_ac1 a₂ ha₂).symm hF2 hS1 rfl
    · rcases Finset.mem_insert.mp hK1 with h1 | hS1 <;> rcases Finset.mem_insert.mp hK2 with h2 | hS2
      · exact ha12 (h1.symm.trans h2)
      · exact (mem_s1Set.mp hS2).1 (h1 ▸ hL₁sub ha₁)
      · exact (mem_s1Set.mp hS1).1 (h2 ▸ hL₁sub ha₂)
      · exact s1_ne_s1 hS1 hS2 ha12 rfl
  have h1block : ∀ a ∈ L₁, ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ V_b a) ∧
      P.head hP ∈ F_b a ∧ P.getLast hP ∈ F_b a := by
    intro a ha
    have hdisjFK : Disjoint (F_b a) (K_b a) := by
      rw [Finset.disjoint_left]
      intro z hzF hzK
      rcases Finset.mem_insert.mp hzK with rfl | hzS
      · exact (mem_s2Set.mp hzF).1 (hL₁sub ha)
      · exact s2_ne_s1 (hne_ac1 a ha).symm hzF hzS rfl
    have hjoin : ∀ u ∈ K_b a, ∀ y ∈ F_b a, G.Adj u y := fun u hu y hy => by
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact (s2_adj_right hy).symm
      · exact hLeft.2.2.2.2 a ha u huS y hy
    exact block_one_pathCover G hdisjFK (by have := hFb_ge3 a ha; omega) (hα_Fb a ha)
      (s1Set_insert_clique hIind hImax (hL₁sub ha)) hjoin (Or.inl ⟨a, Finset.mem_insert_self a _⟩)
  obtain ⟨⟨y₁, hy₁F, y₂, hy₂F, hy12⟩, ⟨P_F, hPFne, hPFnd, hPFch, hPFcov, hPFh, hPFl⟩,
      ⟨P_F1, P_F2, hPF1ne, hPF2ne, hPF12nd, hPF1ch, hPF2ch, hPF12cov, hPF1h, hPF1l, hPF2h, hPF2l⟩⟩ :=
    multipartite_fan_covers G L₁ hL₁ne V_b F_b hVb_disj hF_cross h1block (fun h1 => by omega)
  have ⟨hPF1nd, hPF2nd, hdisj12⟩ := List.nodup_append.mp hPF12nd
  have hFsub : F ⊆ F_all := fun z hz => by
    obtain ⟨a, ha, hzF⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_union_left _ hzF⟩
  have hred := k3_module_fan_reduction G h3 H_A F_all F Finset.sdiff_disjoint
    (Finset.sdiff_union_of_subset (Finset.subset_univ _)) hFsub hHA2 hFall3 hHA_conn hmod
    hy₁F hy₂F hy12 P_F hPFne hPFnd hPFch hPFcov hPFh hPFl
    P_F1 P_F2 hPF1ne hPF2ne hPF1nd hPF2nd (fun x hx1 hx2 => hdisj12 x hx1 x hx2 rfl)
    hPF1ch hPF2ch (fun x => by simpa only [List.mem_append] using hPF12cov x) hPF1h hPF1l hPF2h hPF2l
  have hVcard_lt : (H_A ∪ {y₁, y₂}).card < Fintype.card α := by
    have hlt := hred.2.2.1
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at hlt
    exact hlt
  exact hred.2.2.2 (hmin (H_A ∪ {y₁, y₂}) hVcard_lt hred.2.1)

/-! ### Section 5: Subcase M2-Ib — `K₃ + Star` -/

/-- `S₁` adjacency/non-adjacency properties in `K₃ + Star` (triangle `{c₀, c₁, c₂}` + leaves `L` at `c₀`). -/
private lemma m2_k3Star_s1_props {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {c₀ c₁ c₂ : α} {L : Finset α}
    (hc₀I : c₀ ∈ I) (hc₁I : c₁ ∈ I) (hc₂I : c₂ ∈ I)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hLsub : L ⊆ I) (hc₀L : c₀ ∉ L) (hc₁L : c₁ ∉ L) (hc₂L : c₂ ∉ L)
    (hLne : L.Nonempty)
    (hM1_ne : (s2Set G I c₀ c₁).Nonempty)
    (_hM2_ne : (s2Set G I c₀ c₂).Nonempty)
    (hY_ne : (s2Set G I c₁ c₂).Nonempty)
    (hB_ne : ∀ b ∈ L, (s2Set G I c₀ b).Nonempty) :
    (∀ v ∈ s1Set G I c₀, ∀ y ∈ s2Set G I c₁ c₂, ¬G.Adj v y) ∧
    (∀ v ∈ s1Set G I c₁, ∀ b ∈ L, ∀ x ∈ s2Set G I c₀ b, ¬G.Adj v x) ∧
    (∀ v ∈ s1Set G I c₂, ∀ b ∈ L, ∀ x ∈ s2Set G I c₀ b, ¬G.Adj v x) ∧
    (∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ y ∈ s2Set G I c₁ c₂, ¬G.Adj u y) ∧
    (∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ m₁ ∈ s2Set G I c₀ c₁, ¬G.Adj u m₁) ∧
    (∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ m₂ ∈ s2Set G I c₀ c₂, ¬G.Adj u m₂) ∧
    (∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ b' ∈ L, b' ≠ b → ∀ x' ∈ s2Set G I c₀ b', ¬G.Adj u x') ∧
    (∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ x ∈ s2Set G I c₀ b, G.Adj u x) := by
  have hne_b0 : ∀ b ∈ L, b ≠ c₀ := fun b hb h => hc₀L (h ▸ hb)
  have hne_b1 : ∀ b ∈ L, b ≠ c₁ := fun b hb h => hc₁L (h ▸ hb)
  have hne_b2 : ∀ b ∈ L, b ≠ c₂ := fun b hb h => hc₂L (h ▸ hb)
  -- `P₄`s `(b, c₀, c₁, c₂)` and `(b, c₀, c₂, c₁)` give forced edges!
  have hP4_1 : ∀ b ∈ L, ∀ x ∈ s2Set G I c₀ b, ∀ m₁ ∈ s2Set G I c₀ c₁, ∀ y ∈ s2Set G I c₁ c₂,
      ¬G.Adj x y ∧ G.Adj x m₁ ∧ G.Adj m₁ y := fun b hb x hx m₁ hm₁ y hy =>
    m2_p4_forced_edges ht5 hIind (hLsub hb) hc₀I hc₁I hc₂I
      (hne_b0 b hb) (hne_b1 b hb) (hne_b2 b hb) h01 h02 h12 (s2_comm hx) hm₁ hy
  have hP4_2 : ∀ b ∈ L, ∀ x ∈ s2Set G I c₀ b, ∀ m₂ ∈ s2Set G I c₀ c₂, ∀ y ∈ s2Set G I c₁ c₂,
      ¬G.Adj x y ∧ G.Adj x m₂ ∧ G.Adj m₂ y := fun b hb x hx m₂ hm₂ y hy =>
    m2_p4_forced_edges ht5 hIind (hLsub hb) hc₀I hc₂I hc₁I
      (hne_b0 b hb) (hne_b2 b hb) (hne_b1 b hb) h02 h01 h12.symm (s2_comm hx) hm₂ (s2_comm hy)
  -- 1. `v ∈ S₁(c₀)` misses `y ∈ S₂(c₁, c₂)`.
  have h1 : ∀ v ∈ s1Set G I c₀, ∀ y ∈ s2Set G I c₁ c₂, ¬G.Adj v y := by
    intro v hv y hy hvy
    obtain ⟨b₀, hb₀⟩ := hLne
    obtain ⟨x, hx⟩ := hB_ne b₀ hb₀
    obtain ⟨m₁, hm₁⟩ := hM1_ne
    have hnx_y := (hP4_1 b₀ hb₀ x hx m₁ hm₁ y hy).1
    have hvI := (mem_s1Set.mp hv).1
    have hxI := (mem_s2Set.mp hx).1
    have hyI := (mem_s2Set.mp hy).1
    have hb₀I := hLsub hb₀
    by_cases hvx : G.Adj v x
    · exact no_broom6_of_tree_le_five ht5
        (s2_adj_right hx).symm hvx.symm hvy (s2_adj_left hy) (s2_adj_right hy)
        (fun h => s1_not_adj_I hv hb₀I (hne_b0 b₀ hb₀) h.symm)
        (fun h => s2_not_adj_I hy hb₀I (hne_b1 b₀ hb₀) (hne_b2 b₀ hb₀) h.symm)
        (hIind hb₀I hc₁I (hne_b1 b₀ hb₀)) (hIind hb₀I hc₂I (hne_b2 b₀ hb₀))
        hnx_y
        (s2_not_adj_I hx hc₁I h01.symm (hne_b1 b₀ hb₀).symm)
        (s2_not_adj_I hx hc₂I h02.symm (hne_b2 b₀ hb₀).symm)
        (s1_not_adj_I hv hc₁I h01.symm) (s1_not_adj_I hv hc₂I h02.symm) (hIind hc₁I hc₂I h12)
        (I_ne_S hb₀I hvI) (I_ne_S hb₀I hyI) (hne_b1 b₀ hb₀) (hne_b2 b₀ hb₀)
        (s2_ne_s2_of_not_mem hx hy h01 h02) (S_ne_I hxI hc₁I) (S_ne_I hxI hc₂I)
        (S_ne_I hvI hc₁I) (S_ne_I hvI hc₂I) h12
    · exact no_P6_of_tree_le_five ht5
        (s2_adj_right hx).symm (s2_adj_left hx) (s1_adj hv).symm hvy (s2_adj_right hy)
        (hIind hb₀I hc₀I (hne_b0 b₀ hb₀))
        (fun h => s1_not_adj_I hv hb₀I (hne_b0 b₀ hb₀) h.symm)
        (fun h => s2_not_adj_I hy hb₀I (hne_b1 b₀ hb₀) (hne_b2 b₀ hb₀) h.symm)
        (hIind hb₀I hc₂I (hne_b2 b₀ hb₀))
        (fun h => hvx h.symm) hnx_y (s2_not_adj_I hx hc₂I h02.symm (hne_b2 b₀ hb₀).symm)
        (fun h => s2_not_adj_I hy hc₀I h01 h02 h.symm) (hIind hc₀I hc₂I h02)
        (s1_not_adj_I hv hc₂I h02.symm)
        (hne_b0 b₀ hb₀) (I_ne_S hb₀I hvI) (I_ne_S hb₀I hyI) (hne_b2 b₀ hb₀)
        (s2_ne_s1 (hne_b0 b₀ hb₀).symm hx hv) (s2_ne_s2_of_not_mem hx hy h01 h02)
        (S_ne_I hxI hc₂I) (I_ne_S hc₀I hyI) h02 (S_ne_I hvI hc₂I)
  -- 2 & 3. `v ∈ S₁(c₁)` (and symmetrically `S₁(c₂)`) misses `x ∈ S₂(c₀, b)`.
  have hS1_tri_not_x : ∀ {t₁ t₂ : α}, t₁ ∈ I → t₂ ∈ I → c₀ ≠ t₁ → c₀ ≠ t₂ → t₁ ≠ t₂ →
      t₁ ∉ L → t₂ ∉ L → (s2Set G I t₁ t₂).Nonempty →
      ∀ v ∈ s1Set G I t₁, ∀ b ∈ L, ∀ x ∈ s2Set G I c₀ b, ¬G.Adj v x := by
    intro t₁ t₂ ht₁I ht₂I h0t1 h0t2 ht12 ht1L ht2L hY' v hv b hb x hx hvx
    obtain ⟨y, hy⟩ := hY'
    have hbt1 : b ≠ t₁ := fun h => ht1L (h ▸ hb)
    have hbt2 : b ≠ t₂ := fun h => ht2L (h ▸ hb)
    have hnx_y : ¬G.Adj x y :=
      s2Set_disj_not_adj ht5 hIind (hne_b0 b hb).symm ht12 h0t1 h0t2 hbt1 hbt2 hx hy
    have hvI := (mem_s1Set.mp hv).1
    have hxI := (mem_s2Set.mp hx).1
    have hyI := (mem_s2Set.mp hy).1
    have hbI := hLsub hb
    by_cases hvy : G.Adj v y
    · exact no_broom6_of_tree_le_five ht5
        (s2_adj_right hy).symm hvy.symm hvx (s2_adj_left hx) (s2_adj_right hx)
        (fun h => s1_not_adj_I hv ht₂I ht12.symm h.symm)
        (fun h => s2_not_adj_I hx ht₂I h0t2.symm hbt2.symm h.symm)
        (hIind ht₂I hc₀I h0t2.symm) (hIind ht₂I hbI hbt2.symm)
        (fun h => hnx_y h.symm)
        (s2_not_adj_I hy hc₀I h0t1 h0t2) (s2_not_adj_I hy hbI hbt1 hbt2)
        (s1_not_adj_I hv hc₀I h0t1) (s1_not_adj_I hv hbI hbt1) (hIind hc₀I hbI (hne_b0 b hb).symm)
        (I_ne_S ht₂I hvI) (I_ne_S ht₂I hxI) h0t2.symm hbt2.symm
        (s2_ne_s2_of_not_mem hx hy h0t1 h0t2).symm (S_ne_I hyI hc₀I) (S_ne_I hyI hbI)
        (S_ne_I hvI hc₀I) (S_ne_I hvI hbI) (hne_b0 b hb).symm
    · exact no_P6_of_tree_le_five ht5
        (s2_adj_right hy).symm (s2_adj_left hy) (s1_adj hv).symm hvx (s2_adj_right hx)
        (hIind ht₂I ht₁I ht12.symm)
        (fun h => s1_not_adj_I hv ht₂I ht12.symm h.symm)
        (fun h => s2_not_adj_I hx ht₂I h0t2.symm hbt2.symm h.symm)
        (hIind ht₂I hbI hbt2.symm)
        (fun h => hvy h.symm) (fun h => hnx_y h.symm) (s2_not_adj_I hy hbI hbt1 hbt2)
        (fun h => s2_not_adj_I hx ht₁I h0t1.symm hbt1.symm h.symm) (hIind ht₁I hbI hbt1.symm)
        (s1_not_adj_I hv hbI hbt1)
        ht12.symm (I_ne_S ht₂I hvI) (I_ne_S ht₂I hxI) hbt2.symm
        (s2_ne_s1 ht12 hy hv) (s2_ne_s2_of_not_mem hx hy h0t1 h0t2).symm (S_ne_I hyI hbI)
        (I_ne_S ht₁I hxI) hbt1.symm (S_ne_I hvI hbI)
  have h2 : ∀ v ∈ s1Set G I c₁, ∀ b ∈ L, ∀ x ∈ s2Set G I c₀ b, ¬G.Adj v x :=
    hS1_tri_not_x hc₁I hc₂I h01 h02 h12 hc₁L hc₂L hY_ne
  have hY_ne' : (s2Set G I c₂ c₁).Nonempty := by obtain ⟨y, hy⟩ := hY_ne; exact ⟨y, s2_comm hy⟩
  have h3 : ∀ v ∈ s1Set G I c₂, ∀ b ∈ L, ∀ x ∈ s2Set G I c₀ b, ¬G.Adj v x :=
    hS1_tri_not_x hc₂I hc₁I h02 h01 h12.symm hc₂L hc₁L hY_ne'
  -- 4. `u ∈ S₁(b)` misses `y ∈ S₂(c₁, c₂)`.
  have h4 : ∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ y ∈ s2Set G I c₁ c₂, ¬G.Adj u y := by
    intro b hb u hu y hy huy
    obtain ⟨x, hx⟩ := hB_ne b hb
    obtain ⟨m₁, hm₁⟩ := hM1_ne
    have hnx_y := (hP4_1 b hb x hx m₁ hm₁ y hy).1
    have huI := (mem_s1Set.mp hu).1
    have hxI := (mem_s2Set.mp hx).1
    have hyI := (mem_s2Set.mp hy).1
    have hbI := hLsub hb
    by_cases hux : G.Adj u x
    · exact no_broom6_of_tree_le_five ht5
        (s2_adj_left hx).symm hux.symm huy (s2_adj_left hy) (s2_adj_right hy)
        (fun h => s1_not_adj_I hu hc₀I (hne_b0 b hb).symm h.symm)
        (fun h => s2_not_adj_I hy hc₀I h01 h02 h.symm)
        (hIind hc₀I hc₁I h01) (hIind hc₀I hc₂I h02)
        hnx_y
        (s2_not_adj_I hx hc₁I h01.symm (hne_b1 b hb).symm)
        (s2_not_adj_I hx hc₂I h02.symm (hne_b2 b hb).symm)
        (s1_not_adj_I hu hc₁I (hne_b1 b hb).symm) (s1_not_adj_I hu hc₂I (hne_b2 b hb).symm)
        (hIind hc₁I hc₂I h12)
        (I_ne_S hc₀I huI) (I_ne_S hc₀I hyI) h01 h02
        (s2_ne_s2_of_not_mem hx hy h01 h02) (S_ne_I hxI hc₁I) (S_ne_I hxI hc₂I)
        (S_ne_I huI hc₁I) (S_ne_I huI hc₂I) h12
    · exact no_P6_of_tree_le_five ht5
        (s2_adj_right hy).symm huy.symm (s1_adj hu) (s2_adj_right hx).symm (s2_adj_left hx)
        (fun h => s1_not_adj_I hu hc₂I (hne_b2 b hb).symm h.symm)
        (hIind hc₂I hbI (hne_b2 b hb).symm)
        (fun h => s2_not_adj_I hx hc₂I h02.symm (hne_b2 b hb).symm h.symm)
        (hIind hc₂I hc₀I h02.symm)
        (s2_not_adj_I hy hbI (hne_b1 b hb) (hne_b2 b hb))
        (fun h => hnx_y h.symm) (s2_not_adj_I hy hc₀I h01 h02)
        hux (s1_not_adj_I hu hc₀I (hne_b0 b hb).symm) (hIind hbI hc₀I (hne_b0 b hb))
        (I_ne_S hc₂I huI) (hne_b2 b hb).symm (I_ne_S hc₂I hxI) h02.symm
        (S_ne_I hyI hbI) (s2_ne_s2_of_not_mem hx hy h01 h02).symm (S_ne_I hyI hc₀I)
        (s2_ne_s1 (hne_b0 b hb).symm hx hu).symm (S_ne_I huI hc₀I) (hne_b0 b hb)
  -- 5 & 6. `u ∈ S₁(b)` misses `m₁ ∈ S₂(c₀, c₁)` and `m₂ ∈ S₂(c₀, c₂)`.
  have hS1b_not_m : ∀ {t₁ t₂ : α}, t₁ ∈ I → t₂ ∈ I → c₀ ≠ t₁ → c₀ ≠ t₂ → t₁ ≠ t₂ →
      t₁ ∉ L → t₂ ∉ L → (s2Set G I t₁ t₂).Nonempty →
      (∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ y ∈ s2Set G I t₁ t₂, ¬G.Adj u y) →
      ∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ m ∈ s2Set G I c₀ t₁, ¬G.Adj u m := by
    intro t₁ t₂ ht₁I ht₂I h0t1 h0t2 ht12 ht1L ht2L hY' hno_y b hb u hu m hm hum
    obtain ⟨y, hy⟩ := hY'
    obtain ⟨x, hx⟩ := hB_ne b hb
    have hbt1 : b ≠ t₁ := fun h => ht1L (h ▸ hb)
    have hbt2 : b ≠ t₂ := fun h => ht2L (h ▸ hb)
    have hmy := (m2_p4_forced_edges ht5 hIind (hLsub hb) hc₀I ht₁I ht₂I
      (hne_b0 b hb) hbt1 hbt2 h0t1 h0t2 ht12 (s2_comm hx) hm hy).2.2
    have huI := (mem_s1Set.mp hu).1
    have hmI := (mem_s2Set.mp hm).1
    have hyI := (mem_s2Set.mp hy).1
    have hbI := hLsub hb
    exact no_subdividedClaw6_of_tree_le_five ht5
      (s2_adj_left hm) hmy hum.symm (s2_adj_right hy) (s1_adj hu)
      (fun h => hno_y b hb u hu y hy h.symm)
      (fun h => s2_not_adj_I hy hc₀I h0t1 h0t2 h.symm)
      (fun h => s1_not_adj_I hu hc₀I (hne_b0 b hb).symm h.symm)
      (s2_not_adj_I hm ht₂I h0t2.symm ht12.symm) (hIind hc₀I ht₂I h0t2)
      (s1_not_adj_I hu ht₂I hbt2.symm)
      (s2_not_adj_I hm hbI (hne_b0 b hb) hbt1) (hIind hc₀I hbI (hne_b0 b hb).symm)
      (s2_not_adj_I hy hbI hbt1 hbt2) (hIind ht₂I hbI hbt2.symm)
      (I_ne_S hc₀I hyI) (I_ne_S hc₀I huI) (s2_ne_s1 ht12 hy hu)
      (S_ne_I hmI ht₂I) h0t2 (S_ne_I huI ht₂I)
      (S_ne_I hmI hbI) (hne_b0 b hb).symm (S_ne_I hyI hbI) hbt2.symm
  have h5 : ∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ m₁ ∈ s2Set G I c₀ c₁, ¬G.Adj u m₁ :=
    hS1b_not_m hc₁I hc₂I h01 h02 h12 hc₁L hc₂L hY_ne h4
  have h6 : ∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ m₂ ∈ s2Set G I c₀ c₂, ¬G.Adj u m₂ :=
    hS1b_not_m hc₂I hc₁I h02 h01 h12.symm hc₂L hc₁L hY_ne'
      (fun b hb u hu y hy => h4 b hb u hu y (s2_comm hy))
  -- 7. `u ∈ S₁(b)` misses `x' ∈ S₂(c₀, b')` (`b' ≠ b ∈ L`).
  have h7 : ∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ b' ∈ L, b' ≠ b → ∀ x' ∈ s2Set G I c₀ b', ¬G.Adj u x' := by
    intro b hb u hu b' hb' hb'b x' hx' hux'
    obtain ⟨m₁, hm₁⟩ := hM1_ne
    obtain ⟨y, hy⟩ := hY_ne
    have hF' := hP4_1 b' hb' x' hx' m₁ hm₁ y hy
    have huI := (mem_s1Set.mp hu).1
    have hx'I := (mem_s2Set.mp hx').1
    have hm₁I := (mem_s2Set.mp hm₁).1
    have hyI := (mem_s2Set.mp hy).1
    have hbI := hLsub hb
    have hb'I := hLsub hb'
    exact no_subdividedClaw6_of_tree_le_five ht5
      (s2_adj_right hx') hux'.symm hF'.2.1 (s1_adj hu) hF'.2.2
      (h5 b hb u hu m₁ hm₁)
      (fun h => s1_not_adj_I hu hb'I hb'b h.symm)
      (fun h => s2_not_adj_I hm₁ hb'I (hne_b0 b' hb') (hne_b1 b' hb') h.symm)
      (s2_not_adj_I hx' hbI (hne_b0 b hb) hb'b.symm) (hIind hb'I hbI hb'b)
      (s2_not_adj_I hm₁ hbI (hne_b0 b hb) (hne_b1 b hb))
      hF'.1
      (fun h => s2_not_adj_I hy hb'I (hne_b1 b' hb') (hne_b2 b' hb') h.symm)
      (h4 b hb u hu y hy)
      (fun h => s2_not_adj_I hy hbI (hne_b1 b hb) (hne_b2 b hb) h.symm)
      (I_ne_S hb'I huI) (I_ne_S hb'I hm₁I) (s2_ne_s1 h01 hm₁ hu).symm
      (S_ne_I hx'I hbI) hb'b (S_ne_I hm₁I hbI)
      (s2_ne_s2_of_not_mem hx' hy h01 h02) (I_ne_S hb'I hyI)
      (s2_ne_s1 h12 hy hu).symm (I_ne_S hbI hyI)
  -- 8. `u ∈ S₁(b)` sees every `x ∈ S₂(c₀, b)`.
  have h8 : ∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ x ∈ s2Set G I c₀ b, G.Adj u x := by
    intro b hb u hu x hx
    by_contra hnux
    obtain ⟨m₁, hm₁⟩ := hM1_ne
    obtain ⟨y, hy⟩ := hY_ne
    have hF := hP4_1 b hb x hx m₁ hm₁ y hy
    have huI := (mem_s1Set.mp hu).1
    have hxI := (mem_s2Set.mp hx).1
    have hm₁I := (mem_s2Set.mp hm₁).1
    have hyI := (mem_s2Set.mp hy).1
    have hbI := hLsub hb
    exact no_P6_of_tree_le_five ht5
      (s1_adj hu) (s2_adj_right hx).symm hF.2.1 hF.2.2 (s2_adj_right hy)
      hnux (h5 b hb u hu m₁ hm₁) (h4 b hb u hu y hy) (s1_not_adj_I hu hc₂I (hne_b2 b hb).symm)
      (fun h => s2_not_adj_I hm₁ hbI (hne_b0 b hb) (hne_b1 b hb) h.symm)
      (fun h => s2_not_adj_I hy hbI (hne_b1 b hb) (hne_b2 b hb) h.symm)
      (hIind hbI hc₂I (hne_b2 b hb))
      hF.1 (s2_not_adj_I hx hc₂I h02.symm (hne_b2 b hb).symm)
      (s2_not_adj_I hm₁ hc₂I h02.symm h12.symm)
      (s2_ne_s1 (hne_b0 b hb).symm hx hu).symm (s2_ne_s1 h01 hm₁ hu).symm
      (s2_ne_s1 h12 hy hu).symm (S_ne_I huI hc₂I)
      (I_ne_S hbI hm₁I) (I_ne_S hbI hyI) (hne_b2 b hb)
      (s2_ne_s2_of_not_mem hx hy h01 h02) (S_ne_I hxI hc₂I) (S_ne_I hm₁I hc₂I)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Subcase M2-Ib (`K₃ + Star`)**: reduces via `multipartite_fan_covers` + `k3_module_fan_reduction`. -/
private lemma m2_k3Star_hasHamiltonianPath {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h3 : 3 ≤ vertexConnectivity G) (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) → HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {c₀ c₁ c₂ : α} {L : Finset α}
    (hc₀I : c₀ ∈ I) (hc₁I : c₁ ∈ I) (hc₂I : c₂ ∈ I)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hLsub : L ⊆ I) (hc₀L : c₀ ∉ L) (hc₁L : c₁ ∉ L) (hc₂L : c₂ ∉ L)
    (hI_eq : I = insert c₀ (insert c₁ (insert c₂ L)))
    (hL2 : 2 ≤ L.card)
    (hM1_ne : (s2Set G I c₀ c₁).Nonempty)
    (hM2_ne : (s2Set G I c₀ c₂).Nonempty)
    (hY_ne : (s2Set G I c₁ c₂).Nonempty)
    (hB_ne : ∀ b ∈ L, (s2Set G I c₀ b).Nonempty)
    (hH₂_only : ∀ u v : α, (h2Graph G I).Adj u v →
      ({u, v} : Finset α) = {c₀, c₁} ∨ ({u, v} : Finset α) = {c₀, c₂} ∨
      ({u, v} : Finset α) = {c₁, c₂} ∨ (∃ b ∈ L, ({u, v} : Finset α) = {c₀, b})) :
    HasHamiltonianPath G := by
  classical
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  have hne_b0 : ∀ b ∈ L, b ≠ c₀ := fun b hb h => hc₀L (h ▸ hb)
  have hne_b1 : ∀ b ∈ L, b ≠ c₁ := fun b hb h => hc₁L (h ▸ hb)
  have hne_b2 : ∀ b ∈ L, b ≠ c₂ := fun b hb h => hc₂L (h ▸ hb)
  have hP4_1 : ∀ b ∈ L, ∀ x ∈ s2Set G I c₀ b, ∀ m₁ ∈ s2Set G I c₀ c₁, ∀ y ∈ s2Set G I c₁ c₂,
      ¬G.Adj x y ∧ G.Adj x m₁ ∧ G.Adj m₁ y := fun b hb x hx m₁ hm₁ y hy =>
    m2_p4_forced_edges ht5 hIind (hLsub hb) hc₀I hc₁I hc₂I
      (hne_b0 b hb) (hne_b1 b hb) (hne_b2 b hb) h01 h02 h12 (s2_comm hx) hm₁ hy
  have hP4_2 : ∀ b ∈ L, ∀ x ∈ s2Set G I c₀ b, ∀ m₂ ∈ s2Set G I c₀ c₂, ∀ y ∈ s2Set G I c₁ c₂,
      ¬G.Adj x y ∧ G.Adj x m₂ ∧ G.Adj m₂ y := fun b hb x hx m₂ hm₂ y hy =>
    m2_p4_forced_edges ht5 hIind (hLsub hb) hc₀I hc₂I hc₁I
      (hne_b0 b hb) (hne_b2 b hb) (hne_b1 b hb) h02 h01 h12.symm (s2_comm hx) hm₂ (s2_comm hy)
  have hS1 := m2_k3Star_s1_props ht5 hIind hc₀I hc₁I hc₂I h01 h02 h12 hLsub hc₀L hc₁L hc₂L
    hLne hM1_ne hM2_ne hY_ne hB_ne
  have hclass : ∀ v : α, v ∉ I →
      (∃ w ∈ I, v ∈ s1Set G I w) ∨ v ∈ s2Set G I c₀ c₁ ∨ v ∈ s2Set G I c₀ c₂ ∨
      v ∈ s2Set G I c₁ c₂ ∨ (∃ b ∈ L, v ∈ s2Set G I c₀ b) := by
    intro v hvI
    have h1 := (indepNbhd_card_bounds ht5 hIind hImax hvI).1
    have h2 := hle2 v hvI
    by_cases hc1 : (indepNbhd G I v).card = 1
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
      exact Or.inl ⟨w, (mem_indepNbhd.mp (hw.symm ▸ Finset.mem_singleton_self w)).1, mem_s1Set.mpr ⟨hvI, hw⟩⟩
    · obtain ⟨p, q, hpq, hMeq⟩ := exists_pair_of_card_eq_two (show (indepNbhd G I v).card = 2 by omega)
      have hpI := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_self p {q})).1
      have hqI := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
      rcases hH₂_only p q ⟨hpI, hqI, hpq, v, hvI, hMeq⟩ with heq | heq | heq | ⟨b, hb, heq⟩
      · exact Or.inr (Or.inl (mem_s2Set.mpr ⟨hvI, hMeq.trans heq⟩))
      · exact Or.inr (Or.inr (Or.inl (mem_s2Set.mpr ⟨hvI, hMeq.trans heq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_s2Set.mpr ⟨hvI, hMeq.trans heq⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hb, mem_s2Set.mpr ⟨hvI, hMeq.trans heq⟩⟩)))
  -- 1. Complete multipartite `F`.
  have hF_cross : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ →
      ∀ x₁ ∈ s2Set G I c₀ b₁, ∀ x₂ ∈ s2Set G I c₀ b₂, G.Adj x₁ x₂ := by
    intro b₁ hb₁ b₂ hb₂ hb12 x₁ hx₁ x₂ hx₂
    by_contra hnx12
    obtain ⟨m₁, hm₁⟩ := hM1_ne
    obtain ⟨y, hy⟩ := hY_ne
    have hF1 := hP4_1 b₁ hb₁ x₁ hx₁ m₁ hm₁ y hy
    have hF2 := hP4_1 b₂ hb₂ x₂ hx₂ m₁ hm₁ y hy
    have hm₁I := (mem_s2Set.mp hm₁).1
    have hyI := (mem_s2Set.mp hy).1
    have hx₁I := (mem_s2Set.mp hx₁).1
    have hx₂I := (mem_s2Set.mp hx₂).1
    have hb₁I := hLsub hb₁
    have hb₂I := hLsub hb₂
    exact no_subdividedClaw6_of_tree_le_five ht5
      hF1.2.2 hF1.2.1.symm hF2.2.1.symm (s2_adj_right hx₁) (s2_adj_right hx₂)
      hnx12 (fun h => hF1.1 h.symm) (fun h => hF2.1 h.symm)
      (s2_not_adj_I hm₁ hb₁I (hne_b0 b₁ hb₁) (hne_b1 b₁ hb₁))
      (s2_not_adj_I hy hb₁I (hne_b1 b₁ hb₁) (hne_b2 b₁ hb₁))
      (s2_not_adj_I hx₂ hb₁I (hne_b0 b₁ hb₁) hb12)
      (s2_not_adj_I hm₁ hb₂I (hne_b0 b₂ hb₂) (hne_b1 b₂ hb₂))
      (s2_not_adj_I hy hb₂I (hne_b1 b₂ hb₂) (hne_b2 b₂ hb₂))
      (s2_not_adj_I hx₁ hb₂I (hne_b0 b₂ hb₂) hb12.symm) (hIind hb₁I hb₂I hb12)
      (s2_ne_s2_of_not_mem hx₁ hy h01 h02).symm (s2_ne_s2_of_not_mem hx₂ hy h01 h02).symm
      (s2_ne_s2_of_not_mem (s2_comm hx₁) hx₂ (hne_b0 b₁ hb₁) hb12)
      (S_ne_I hm₁I hb₁I) (S_ne_I hyI hb₁I) (S_ne_I hx₂I hb₁I)
      (S_ne_I hm₁I hb₂I) (S_ne_I hyI hb₂I) (S_ne_I hx₁I hb₂I) hb12
  -- 2. `α(S₂(c₀, b)) ≤ 2`.
  have hα_Fb : ∀ b ∈ L, ∀ J : Finset α, J ⊆ s2Set G I c₀ b → G.IsIndepSet (J : Set α) → J.card ≤ 2 := by
    intro b hb J hJsub hJind
    by_contra hgt
    obtain ⟨m₁, hm₁⟩ := hM1_ne
    obtain ⟨y, hy⟩ := hY_ne
    have hm₁I := (mem_s2Set.mp hm₁).1
    have hyI := (mem_s2Set.mp hy).1
    have hmy := (hP4_1 b hb (hB_ne b hb).choose (hB_ne b hb).choose_spec m₁ hm₁ y hy).2.2
    have hy_notJ : y ∉ J := fun hyJ =>
      (s2_ne_s2_of_not_mem (hJsub hyJ) hy h01 h02) rfl
    have hstar : (G.induce ((insert m₁ (insert y J) : Finset α) : Set α)).IsTree :=
      isTree_induce_star m₁ (insert y J) (fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hzJ
        · exact hmy
        · exact (hP4_1 b hb z (hJsub hzJ) m₁ hm₁ y hy).2.1.symm) (fun z₁ hz₁ z₂ hz₂ hne hadj => by
        simp only [Finset.mem_coe, Finset.mem_insert] at hz₁ hz₂
        rcases hz₁ with hz1y | hz₁J <;> rcases hz₂ with hz2y | hz₂J
        · exact hne (hz1y.trans hz2y.symm)
        · subst z₁; exact (hP4_1 b hb z₂ (hJsub hz₂J) m₁ hm₁ y hy).1 hadj.symm
        · subst z₂; exact (hP4_1 b hb z₁ (hJsub hz₁J) m₁ hm₁ y hy).1 hadj
        · exact hJind hz₁J hz₂J hne hadj)
    have hc2_not : c₂ ∉ insert m₁ (insert y J) := by
      simp only [Finset.mem_insert]
      rintro (rfl | rfl | hJ)
      · exact hm₁I hc₂I
      · exact hyI hc₂I
      · exact (mem_s2Set.mp (hJsub hJ)).1 hc₂I
    have hT6 := isTree_induce_insert_of_unique_adj hstar hc2_not
      (Finset.mem_insert_of_mem (Finset.mem_insert_self y J)) (s2_adj_right hy).symm (fun w hw hcw => by
      simp only [Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hwJ
      · exact (s2_not_adj_I hm₁ hc₂I h02.symm h12.symm hcw.symm).elim
      · rfl
      · exact (s2_not_adj_I (hJsub hwJ) hc₂I h02.symm (hne_b2 b hb).symm hcw.symm).elim)
    have hm_not : m₁ ∉ insert y J := by
      simp only [Finset.mem_insert]
      rintro (rfl | hmJ)
      · exact s2_ne_s2_of_not_mem hm₁ hy h01 h02 rfl
      · exact s2_ne_s2_of_not_mem (s2_comm hm₁) (hJsub hmJ) h01.symm (hne_b1 b hb).symm rfl
    have hle := card_le_largestInducedTreeSize hT6
    rw [Finset.card_insert_of_notMem hc2_not, Finset.card_insert_of_notMem hm_not,
      Finset.card_insert_of_notMem hy_notJ] at hle
    omega
  -- 3. `S₁(b)` (`b ∈ L`) misses `S₁(w)` (`w ≠ b`).
  have hS1b_not_S1w : ∀ b ∈ L, ∀ u ∈ s1Set G I b, ∀ w ∈ I, w ≠ b → ∀ v ∈ s1Set G I w, ¬G.Adj u v := by
    intro b hb u hu w hwI hwb v hv huv
    obtain ⟨m₁, hm₁⟩ := hM1_ne
    obtain ⟨x, hx⟩ := hB_ne b hb
    obtain ⟨y, hy⟩ := hY_ne
    have hF1 := hP4_1 b hb x hx m₁ hm₁ y hy
    have huI := (mem_s1Set.mp hu).1
    have hvI := (mem_s1Set.mp hv).1
    have hxI := (mem_s2Set.mp hx).1
    have hm₁I := (mem_s2Set.mp hm₁).1
    have hyI := (mem_s2Set.mp hy).1
    have hbI := hLsub hb
    rw [hI_eq] at hwI
    simp only [Finset.mem_insert] at hwI
    rcases hwI with rfl | rfl | rfl | hwL
    · -- `w = c₀`
      by_cases hvm : G.Adj v m₁
      · exact no_P6_of_tree_le_five ht5
          (s1_adj hu).symm huv hvm hF1.2.2 (s2_adj_right hy)
          (fun h => s1_not_adj_I hv hbI (hne_b0 b hb) h.symm)
          (fun h => s2_not_adj_I hm₁ hbI (hne_b0 b hb) (hne_b1 b hb) h.symm)
          (fun h => s2_not_adj_I hy hbI (hne_b1 b hb) (hne_b2 b hb) h.symm)
          (hIind hbI hc₂I (hne_b2 b hb))
          (hS1.2.2.2.2.1 b hb u hu m₁ hm₁) (hS1.2.2.2.1 b hb u hu y hy)
          (s1_not_adj_I hu hc₂I (hne_b2 b hb).symm)
          (hS1.1 v hv y hy) (s1_not_adj_I hv hc₂I h02.symm) (s2_not_adj_I hm₁ hc₂I h02.symm h12.symm)
          (I_ne_S hbI hvI) (I_ne_S hbI hm₁I) (I_ne_S hbI hyI) (hne_b2 b hb)
          (s2_ne_s1 h01 hm₁ hu).symm (s2_ne_s1 h12 hy hu).symm (S_ne_I huI hc₂I)
          (s2_ne_s1 h12 hy hv).symm (S_ne_I hvI hc₂I) (S_ne_I hm₁I hc₂I)
      · exact no_P6_of_tree_le_five ht5
          (s1_adj hu).symm huv (s1_adj hv) (s2_adj_left hm₁).symm hF1.2.2
          (fun h => s1_not_adj_I hv hbI (hne_b0 b hb) h.symm)
          (hIind hbI hc₀I (hne_b0 b hb))
          (fun h => s2_not_adj_I hm₁ hbI (hne_b0 b hb) (hne_b1 b hb) h.symm)
          (fun h => s2_not_adj_I hy hbI (hne_b1 b hb) (hne_b2 b hb) h.symm)
          (s1_not_adj_I hu hc₀I (hne_b0 b hb).symm) (hS1.2.2.2.2.1 b hb u hu m₁ hm₁)
          (hS1.2.2.2.1 b hb u hu y hy)
          hvm (hS1.1 v hv y hy) (fun h => s2_not_adj_I hy hc₀I h01 h02 h.symm)
          (I_ne_S hbI hvI) (hne_b0 b hb) (I_ne_S hbI hm₁I) (I_ne_S hbI hyI)
          (S_ne_I huI hc₀I) (s2_ne_s1 h01 hm₁ hu).symm (s2_ne_s1 h12 hy hu).symm
          (s2_ne_s1 h01 hm₁ hv).symm (s2_ne_s1 h12 hy hv).symm (I_ne_S hc₀I hyI)
    · -- `w = c₁`
      by_cases hvy : G.Adj v y
      · exact no_P6_of_tree_le_five ht5
          (s2_adj_left hx).symm (hS1.2.2.2.2.2.2.2 b hb u hu x hx).symm huv hvy (s2_adj_right hy)
          (fun h => s1_not_adj_I hu hc₀I (hne_b0 b hb).symm h.symm)
          (fun h => s1_not_adj_I hv hc₀I h01 h.symm)
          (fun h => s2_not_adj_I hy hc₀I h01 h02 h.symm)
          (hIind hc₀I hc₂I h02)
          (fun h => hS1.2.1 v hv b hb x hx h.symm) hF1.1
          (s2_not_adj_I hx hc₂I h02.symm (hne_b2 b hb).symm)
          (hS1.2.2.2.1 b hb u hu y hy) (s1_not_adj_I hu hc₂I (hne_b2 b hb).symm)
          (s1_not_adj_I hv hc₂I h12.symm)
          (I_ne_S hc₀I huI) (I_ne_S hc₀I hvI) (I_ne_S hc₀I hyI) h02
          (s2_ne_s1 (hne_b0 b hb).symm hx hv) (s2_ne_s2_of_not_mem hx hy h01 h02) (S_ne_I hxI hc₂I)
          (s2_ne_s1 h12 hy hu).symm (S_ne_I huI hc₂I) (S_ne_I hvI hc₂I)
      · exact no_P6_of_tree_le_five ht5
          (s1_adj hu).symm huv (s1_adj hv) (s2_adj_left hy).symm (s2_adj_right hy)
          (fun h => s1_not_adj_I hv hbI (hne_b1 b hb) h.symm)
          (hIind hbI hc₁I (hne_b1 b hb))
          (fun h => s2_not_adj_I hy hbI (hne_b1 b hb) (hne_b2 b hb) h.symm)
          (hIind hbI hc₂I (hne_b2 b hb))
          (s1_not_adj_I hu hc₁I (hne_b1 b hb).symm) (hS1.2.2.2.1 b hb u hu y hy)
          (s1_not_adj_I hu hc₂I (hne_b2 b hb).symm)
          hvy (s1_not_adj_I hv hc₂I h12.symm) (hIind hc₁I hc₂I h12)
          (I_ne_S hbI hvI) (hne_b1 b hb) (I_ne_S hbI hyI) (hne_b2 b hb)
          (S_ne_I huI hc₁I) (s2_ne_s1 h12 hy hu).symm (S_ne_I huI hc₂I)
          (s2_ne_s1 h12 hy hv).symm (S_ne_I hvI hc₂I) h12
    · -- `w = c₂`
      by_cases hvy : G.Adj v y
      · exact no_P6_of_tree_le_five ht5
          (s2_adj_left hx).symm (hS1.2.2.2.2.2.2.2 b hb u hu x hx).symm huv hvy (s2_adj_left hy)
          (fun h => s1_not_adj_I hu hc₀I (hne_b0 b hb).symm h.symm)
          (fun h => s1_not_adj_I hv hc₀I h02 h.symm)
          (fun h => s2_not_adj_I hy hc₀I h01 h02 h.symm)
          (hIind hc₀I hc₁I h01)
          (fun h => hS1.2.2.1 v hv b hb x hx h.symm) hF1.1
          (s2_not_adj_I hx hc₁I h01.symm (hne_b1 b hb).symm)
          (hS1.2.2.2.1 b hb u hu y hy) (s1_not_adj_I hu hc₁I (hne_b1 b hb).symm)
          (s1_not_adj_I hv hc₁I h12)
          (I_ne_S hc₀I huI) (I_ne_S hc₀I hvI) (I_ne_S hc₀I hyI) h01
          (s2_ne_s1 (hne_b0 b hb).symm hx hv) (s2_ne_s2_of_not_mem hx hy h01 h02) (S_ne_I hxI hc₁I)
          (s2_ne_s1 h12 hy hu).symm (S_ne_I huI hc₁I) (S_ne_I hvI hc₁I)
      · exact no_P6_of_tree_le_five ht5
          (s1_adj hu).symm huv (s1_adj hv) (s2_adj_right hy).symm (s2_adj_left hy)
          (fun h => s1_not_adj_I hv hbI (hne_b2 b hb) h.symm)
          (hIind hbI hc₂I (hne_b2 b hb))
          (fun h => s2_not_adj_I hy hbI (hne_b1 b hb) (hne_b2 b hb) h.symm)
          (hIind hbI hc₁I (hne_b1 b hb))
          (s1_not_adj_I hu hc₂I (hne_b2 b hb).symm) (hS1.2.2.2.1 b hb u hu y hy)
          (s1_not_adj_I hu hc₁I (hne_b1 b hb).symm)
          hvy (s1_not_adj_I hv hc₁I h12) (hIind hc₂I hc₁I h12.symm)
          (I_ne_S hbI hvI) (hne_b2 b hb) (I_ne_S hbI hyI) (hne_b1 b hb)
          (S_ne_I huI hc₂I) (s2_ne_s1 h12 hy hu).symm (S_ne_I huI hc₁I)
          (s2_ne_s1 h12 hy hv).symm (S_ne_I hvI hc₁I) h12.symm
    · -- `w ∈ L \ {b}`
      exact no_P6_of_tree_le_five ht5
        (s1_adj hv).symm huv.symm (hS1.2.2.2.2.2.2.2 b hb u hu x hx) hF1.2.1 hF1.2.2
        (fun h => s1_not_adj_I hu (hLsub hwL) hwb h.symm)
        (fun h => s2_not_adj_I hx (hLsub hwL) (hne_b0 w hwL) hwb h.symm)
        (fun h => s2_not_adj_I hm₁ (hLsub hwL) (hne_b0 w hwL) (hne_b1 w hwL) h.symm)
        (fun h => s2_not_adj_I hy (hLsub hwL) (hne_b1 w hwL) (hne_b2 w hwL) h.symm)
        (hS1.2.2.2.2.2.2.1 w hwL v hv b hb hwb.symm x hx)
        (hS1.2.2.2.2.1 w hwL v hv m₁ hm₁) (hS1.2.2.2.1 w hwL v hv y hy)
        (hS1.2.2.2.2.1 b hb u hu m₁ hm₁) (hS1.2.2.2.1 b hb u hu y hy) hF1.1
        (I_ne_S (hLsub hwL) huI) (I_ne_S (hLsub hwL) hxI) (I_ne_S (hLsub hwL) hm₁I)
        (I_ne_S (hLsub hwL) hyI)
        (s2_ne_s1 (hne_b0 b hb).symm hx hv).symm (s2_ne_s1 h01 hm₁ hv).symm
        (s2_ne_s1 h12 hy hv).symm (s2_ne_s1 h01 hm₁ hu).symm
        (s2_ne_s1 h12 hy hu).symm (s2_ne_s2_of_not_mem hx hy h01 h02)
  -- 4. Define the fan blocks, isolation, exact module, and reduce.
  let F_b (b : α) : Finset α := s2Set G I c₀ b
  let K_b (b : α) : Finset α := insert b (s1Set G I b)
  let V_b (b : α) : Finset α := F_b b ∪ K_b b
  let F : Finset α := L.biUnion F_b
  let F_all : Finset α := L.biUnion V_b
  let H_A : Finset α := Finset.univ \ F_all
  have hKb_isol : ∀ b ∈ L, ∀ u ∈ K_b b, ∀ w : α, G.Adj u w → w ∈ K_b b ∨ w ∈ F_b b := by
    intro b hb u hu w huw
    rcases Finset.mem_insert.mp hu with hub | huS
    · subst u
      have hwI : w ∉ I := fun h => hIind (hLsub hb) h huw.ne huw
      rcases hclass w hwI with ⟨q, _, hwS⟩ | hw1 | hw2 | hw3 | ⟨b', hb', hwb'⟩
      · by_cases hqb : q = b
        · exact Or.inl (Finset.mem_insert_of_mem (hqb ▸ hwS))
        · exact (s1_not_adj_I hwS (hLsub hb) (Ne.symm hqb) huw.symm).elim
      · exact (s2_not_adj_I hw1 (hLsub hb) (hne_b0 b hb) (hne_b1 b hb) huw.symm).elim
      · exact (s2_not_adj_I hw2 (hLsub hb) (hne_b0 b hb) (hne_b2 b hb) huw.symm).elim
      · exact (s2_not_adj_I hw3 (hLsub hb) (hne_b1 b hb) (hne_b2 b hb) huw.symm).elim
      · by_cases hb'b : b' = b
        · exact Or.inr (hb'b ▸ hwb')
        · exact (s2_not_adj_I hwb' (hLsub hb) (hne_b0 b hb) (Ne.symm hb'b) huw.symm).elim
    · by_cases hwI : w ∈ I
      · by_cases hwb : w = b
        · subst hwb; exact Or.inl (Finset.mem_insert_self w _)
        · exact (s1_not_adj_I huS hwI hwb huw).elim
      · rcases hclass w hwI with ⟨q, hqI, hwS⟩ | hw1 | hw2 | hw3 | ⟨b', hb', hwb'⟩
        · by_cases hqb : q = b
          · exact Or.inl (Finset.mem_insert_of_mem (hqb ▸ hwS))
          · exact (hS1b_not_S1w b hb u huS q hqI hqb w hwS huw).elim
        · exact (hS1.2.2.2.2.1 b hb u huS w hw1 huw).elim
        · exact (hS1.2.2.2.2.2.1 b hb u huS w hw2 huw).elim
        · exact (hS1.2.2.2.1 b hb u huS w hw3 huw).elim
        · by_cases hb'b : b' = b
          · exact Or.inr (hb'b ▸ hwb')
          · exact (hS1.2.2.2.2.2.2.1 b hb u huS b' hb' hb'b w hwb' huw).elim
  have hFb_ge3 : ∀ b ∈ L, 3 ≤ (F_b b).card := by
    intro b hb
    refine card_ge_three_of_isolated_block h3 (K := K_b b) (F := F_b b) (a₀ := c₁)
      ⟨b, Finset.mem_insert_self b _⟩ ?_ ?_ ?_ (hKb_isol b hb)
    · intro hm; rcases Finset.mem_insert.mp hm with h | h
      · exact hne_b1 b hb h.symm
      · exact (mem_s1Set.mp h).1 hc₁I
    · intro hm; exact (mem_s2Set.mp hm).1 hc₁I
    · rw [Finset.disjoint_left]
      intro z hzK hzF
      rcases Finset.mem_insert.mp hzK with rfl | hzS
      · exact (mem_s2Set.mp hzF).1 (hLsub hb)
      · exact s2_ne_s1 (hne_b0 b hb).symm hzF hzS rfl
  have hmod : ∀ v ∈ H_A, (∀ y ∈ F, G.Adj v y) ∨ (∀ y ∈ F_all, ¬G.Adj v y) := by
    intro v hvHA
    have hv_notFall := (Finset.mem_sdiff.mp hvHA).2
    have hno_Kb : ∀ b ∈ L, ∀ y ∈ K_b b, ¬G.Adj v y := fun b hb y hy hvy => by
      rcases hKb_isol b hb y hy v hvy.symm with hvK | hvF
      · exact hv_notFall (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_right _ hvK⟩)
      · exact hv_notFall (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_left _ hvF⟩)
    by_cases hvI : v ∈ I
    · by_cases hvc0 : v = c₀
      · subst hvc0
        left; intro y hy
        obtain ⟨b, _, hyF⟩ := Finset.mem_biUnion.mp hy
        exact (s2_adj_left hyF).symm
      · right; intro y hy hvy
        obtain ⟨b, hb, hyV⟩ := Finset.mem_biUnion.mp hy
        rcases Finset.mem_union.mp hyV with hyF | hyK
        · have hvb : v ≠ b := fun h => by
            subst h
            exact hv_notFall (Finset.mem_biUnion.mpr ⟨v, hb, Finset.mem_union_right _ (Finset.mem_insert_self v _)⟩)
          exact s2_not_adj_I hyF hvI hvc0 hvb hvy.symm
        · exact hno_Kb b hb y hyK hvy
    · rcases hclass v hvI with ⟨w, hwI, hvS⟩ | hv1 | hv2 | hv3 | ⟨b, hb, hvb⟩
      · by_cases hwc0 : w = c₀
        · have hvS0 : v ∈ s1Set G I c₀ := hwc0 ▸ hvS
          by_cases hhit : ∃ x₁ ∈ F, G.Adj v x₁
          · left
            obtain ⟨x₁, hx₁F, hvx₁⟩ := hhit
            obtain ⟨b₁, hb₁, hx₁⟩ := Finset.mem_biUnion.mp hx₁F
            intro x₂ hx₂F
            obtain ⟨b₂, hb₂, hx₂⟩ := Finset.mem_biUnion.mp hx₂F
            by_contra hnvx₂
            obtain ⟨m₁, hm₁⟩ := hM1_ne
            obtain ⟨y, hy⟩ := hY_ne
            have hF1 := hP4_1 b₁ hb₁ x₁ hx₁ m₁ hm₁ y hy
            have hF2 := hP4_1 b₂ hb₂ x₂ hx₂ m₁ hm₁ y hy
            have hm₁I := (mem_s2Set.mp hm₁).1
            have hyI := (mem_s2Set.mp hy).1
            have hx₁I := (mem_s2Set.mp hx₁).1
            have hx₂I := (mem_s2Set.mp hx₂).1
            have hb₁I := hLsub hb₁
            have hb₂I := hLsub hb₂
            by_cases hvm : G.Adj v m₁
            · exact no_subdividedClaw6_of_tree_le_five ht5
                hvm.symm hF2.2.2 hF2.2.1.symm (s2_adj_right hy) (s2_adj_right hx₂)
                (fun h => hF2.1 h.symm) (hS1.1 v hvS0 y hy) hnvx₂
                (s2_not_adj_I hm₁ hc₂I h02.symm h12.symm) (s1_not_adj_I hvS0 hc₂I h02.symm)
                (s2_not_adj_I hx₂ hc₂I h02.symm (hne_b2 b₂ hb₂).symm)
                (s2_not_adj_I hm₁ hb₂I (hne_b0 b₂ hb₂) (hne_b1 b₂ hb₂))
                (s1_not_adj_I hvS0 hb₂I (hne_b0 b₂ hb₂))
                (s2_not_adj_I hy hb₂I (hne_b1 b₂ hb₂) (hne_b2 b₂ hb₂))
                (hIind hc₂I hb₂I (hne_b2 b₂ hb₂).symm)
                (s2_ne_s1 h12 hy hvS0).symm (s2_ne_s1 (hne_b0 b₂ hb₂).symm hx₂ hvS0).symm
                (s2_ne_s2_of_not_mem hx₂ hy h01 h02).symm
                (S_ne_I hm₁I hc₂I) (S_ne_I hvI hc₂I) (S_ne_I hx₂I hc₂I)
                (S_ne_I hm₁I hb₂I) (S_ne_I hvI hb₂I) (S_ne_I hyI hb₂I) (hne_b2 b₂ hb₂).symm
            · exact no_broom6_of_tree_le_five ht5
                (s2_adj_right hy).symm hF1.2.2.symm hF1.2.1.symm (s2_adj_right hx₁) hvx₁.symm
                (fun h => s2_not_adj_I hm₁ hc₂I h02.symm h12.symm h.symm)
                (fun h => s2_not_adj_I hx₁ hc₂I h02.symm (hne_b2 b₁ hb₁).symm h.symm)
                (hIind hc₂I hb₁I (hne_b2 b₁ hb₁).symm)
                (fun h => s1_not_adj_I hvS0 hc₂I h02.symm h.symm)
                (fun h => hF1.1 h.symm)
                (s2_not_adj_I hy hb₁I (hne_b1 b₁ hb₁) (hne_b2 b₁ hb₁))
                (fun h => hS1.1 v hvS0 y hy h.symm)
                (s2_not_adj_I hm₁ hb₁I (hne_b0 b₁ hb₁) (hne_b1 b₁ hb₁))
                (fun h => hvm h.symm)
                (fun h => s1_not_adj_I hvS0 hb₁I (hne_b0 b₁ hb₁) h.symm)
                (I_ne_S hc₂I hm₁I) (I_ne_S hc₂I hx₁I) (hne_b2 b₁ hb₁).symm (I_ne_S hc₂I hvI)
                (s2_ne_s2_of_not_mem hx₁ hy h01 h02).symm (S_ne_I hyI hb₁I) (s2_ne_s1 h12 hy hvS0)
                (S_ne_I hm₁I hb₁I) (s2_ne_s1 h01 hm₁ hvS0) (I_ne_S hb₁I hvI)
          · right; push Not at hhit
            intro y hy hvy
            obtain ⟨b, hb, hyV⟩ := Finset.mem_biUnion.mp hy
            rcases Finset.mem_union.mp hyV with hyF | hyK
            · exact hhit y (Finset.mem_biUnion.mpr ⟨b, hb, hyF⟩) hvy
            · exact hno_Kb b hb y hyK hvy
        · right; intro y hy hvy
          obtain ⟨b, hb, hyV⟩ := Finset.mem_biUnion.mp hy
          rcases Finset.mem_union.mp hyV with hyF | hyK
          · rw [hI_eq] at hwI
            simp only [Finset.mem_insert] at hwI
            rcases hwI with rfl | rfl | rfl | hwL
            · exact hwc0 rfl
            · exact hS1.2.1 v hvS b hb y hyF hvy
            · exact hS1.2.2.1 v hvS b hb y hyF hvy
            · exact hv_notFall (Finset.mem_biUnion.mpr ⟨w, hwL,
                Finset.mem_union_right _ (Finset.mem_insert_of_mem hvS)⟩)
          · exact hno_Kb b hb y hyK hvy
      · left; intro y hy
        obtain ⟨b, hb, hyF⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨y₀, hy₀⟩ := hY_ne
        exact (hP4_1 b hb y hyF v hv1 y₀ hy₀).2.1.symm
      · left; intro y hy
        obtain ⟨b, hb, hyF⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨y₀, hy₀⟩ := hY_ne
        exact (hP4_2 b hb y hyF v hv2 y₀ hy₀).2.1.symm
      · right; intro y hy hvy
        obtain ⟨b, hb, hyV⟩ := Finset.mem_biUnion.mp hy
        rcases Finset.mem_union.mp hyV with hyF | hyK
        · obtain ⟨m₁, hm₁⟩ := hM1_ne
          exact (hP4_1 b hb y hyF m₁ hm₁ v hv3).1 hvy.symm
        · exact hno_Kb b hb y hyK hvy
      · exact (hv_notFall (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_left _ hvb⟩)).elim
  -- 5. Connectivity and sizes of `H_A`, `F_all`.
  have hc_notFall : ∀ c ∈ ({c₀, c₁, c₂} : Finset α), c ∉ F_all := by
    intro c hc hF
    have hcI : c ∈ I := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> assumption
    obtain ⟨b, hb, hV⟩ := Finset.mem_biUnion.mp hF
    rcases Finset.mem_union.mp hV with hFb | hKb
    · exact (mem_s2Set.mp hFb).1 hcI
    · rcases Finset.mem_insert.mp hKb with rfl | hS
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact hc₀L hb
        · exact hc₁L hb
        · exact hc₂L hb
      · exact (mem_s1Set.mp hS).1 hcI
  have hc₀HA : c₀ ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc_notFall c₀ (by simp)⟩
  have hc₁HA : c₁ ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc_notFall c₁ (by simp)⟩
  have hc₂HA : c₂ ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc_notFall c₂ (by simp)⟩
  have hHA2 : 2 ≤ H_A.card := by
    have hsub : ({c₀, c₁} : Finset α) ⊆ H_A := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact (by rw [Finset.card_pair h01] : 2 ≤ ({c₀, c₁} : Finset α).card).trans (Finset.card_le_card hsub)
  have hFall3 : 3 ≤ F_all.card := by
    obtain ⟨b₀, hb₀⟩ := hLne
    exact (hFb_ge3 b₀ hb₀).trans (Finset.card_le_card fun z hz =>
      Finset.mem_biUnion.mpr ⟨b₀, hb₀, Finset.mem_union_left _ hz⟩)
  have hHA_conn : (G.induce (H_A : Set α)).Connected := by
    have : Nonempty ↥(H_A : Set α) := ⟨⟨c₀, hc₀HA⟩⟩
    obtain ⟨m₁, hm₁⟩ := hM1_ne
    obtain ⟨m₂, hm₂⟩ := hM2_ne
    have hm₁HA : m₁ ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      obtain ⟨b, hb, hV⟩ := Finset.mem_biUnion.mp h
      rcases Finset.mem_union.mp hV with hF | hK
      · exact s2_ne_s2_of_not_mem (s2_comm hm₁) hF h01.symm (hne_b1 b hb).symm rfl
      · rcases Finset.mem_insert.mp hK with h1 | h2
        · exact (mem_s2Set.mp hm₁).1 (h1.symm ▸ hLsub hb)
        · exact s2_ne_s1 h01 hm₁ h2 rfl⟩
    have hm₂HA : m₂ ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      obtain ⟨b, hb, hV⟩ := Finset.mem_biUnion.mp h
      rcases Finset.mem_union.mp hV with hF | hK
      · exact s2_ne_s2_of_not_mem (s2_comm hm₂) hF h02.symm (hne_b2 b hb).symm rfl
      · rcases Finset.mem_insert.mp hK with h1 | h2
        · exact (mem_s2Set.mp hm₂).1 (h1.symm ▸ hLsub hb)
        · exact s2_ne_s1 h02 hm₂ h2 rfl⟩
    have hc1_to_c0 : (G.induce (H_A : Set α)).Reachable ⟨c₁, hc₁HA⟩ ⟨c₀, hc₀HA⟩ :=
      (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨c₁, hc₁HA⟩ ⟨m₁, hm₁HA⟩ from
        (s2_adj_right hm₁).symm)).trans
      (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨m₁, hm₁HA⟩ ⟨c₀, hc₀HA⟩ from
        s2_adj_left (G := G) hm₁))
    have hc2_to_c0 : (G.induce (H_A : Set α)).Reachable ⟨c₂, hc₂HA⟩ ⟨c₀, hc₀HA⟩ :=
      (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨c₂, hc₂HA⟩ ⟨m₂, hm₂HA⟩ from
        (s2_adj_right hm₂).symm)).trans
      (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨m₂, hm₂HA⟩ ⟨c₀, hc₀HA⟩ from
        s2_adj_left (G := G) hm₂))
    have hreach : ∀ z : ↥(H_A : Set α), (G.induce (H_A : Set α)).Reachable z ⟨c₀, hc₀HA⟩ := by
      rintro ⟨z, hzHA⟩
      have hz_notFall := (Finset.mem_sdiff.mp hzHA).2
      by_cases hzI : z ∈ I
      · rw [hI_eq] at hzI
        simp only [Finset.mem_insert] at hzI
        rcases hzI with rfl | rfl | rfl | hzL
        · exact SimpleGraph.Reachable.refl _
        · exact hc1_to_c0
        · exact hc2_to_c0
        · exact (hz_notFall (Finset.mem_biUnion.mpr ⟨z, hzL, Finset.mem_union_right _ (Finset.mem_insert_self z _)⟩)).elim
      · rcases hclass z hzI with ⟨w, hwI, hzS⟩ | hz1 | hz2 | hz3 | ⟨b, hb, hzb⟩
        · rw [hI_eq] at hwI
          simp only [Finset.mem_insert] at hwI
          rcases hwI with h0 | h1 | h2 | hwL
          · subst w
            exact SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨c₀, hc₀HA⟩ from s1_adj (G := G) hzS)
          · subst w
            exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨c₁, hc₁HA⟩ from
              s1_adj (G := G) hzS)).trans hc1_to_c0
          · subst w
            exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨c₂, hc₂HA⟩ from
              s1_adj (G := G) hzS)).trans hc2_to_c0
          · exact (hz_notFall (Finset.mem_biUnion.mpr ⟨w, hwL,
              Finset.mem_union_right _ (Finset.mem_insert_of_mem hzS)⟩)).elim
        · exact SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨c₀, hc₀HA⟩ from
            s2_adj_left (G := G) hz1)
        · exact SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨c₀, hc₀HA⟩ from
            s2_adj_left (G := G) hz2)
        · exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨c₁, hc₁HA⟩ from
            s2_adj_left (G := G) hz3)).trans hc1_to_c0
        · exact (hz_notFall (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_left _ hzb⟩)).elim
    exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
  -- 6. Apply `multipartite_fan_covers` + `k3_module_fan_reduction`.
  have hVb_disj : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → Disjoint (V_b b₁) (V_b b₂) := by
    intro b₁ hb₁ b₂ hb₂ hb12
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_union.mp hz1 with hF1 | hK1 <;> rcases Finset.mem_union.mp hz2 with hF2 | hK2
    · exact s2_ne_s2_of_not_mem (s2_comm hF1) hF2 (hne_b0 b₁ hb₁) hb12 rfl
    · rcases Finset.mem_insert.mp hK2 with rfl | hS2
      · exact (mem_s2Set.mp hF1).1 (hLsub hb₂)
      · exact s2_ne_s1 (hne_b0 b₁ hb₁).symm hF1 hS2 rfl
    · rcases Finset.mem_insert.mp hK1 with rfl | hS1
      · exact (mem_s2Set.mp hF2).1 (hLsub hb₁)
      · exact s2_ne_s1 (hne_b0 b₂ hb₂).symm hF2 hS1 rfl
    · rcases Finset.mem_insert.mp hK1 with h1 | hS1 <;> rcases Finset.mem_insert.mp hK2 with h2 | hS2
      · exact hb12 (h1.symm.trans h2)
      · exact (mem_s1Set.mp hS2).1 (h1 ▸ hLsub hb₁)
      · exact (mem_s1Set.mp hS1).1 (h2 ▸ hLsub hb₂)
      · exact s1_ne_s1 hS1 hS2 hb12 rfl
  have h1block : ∀ b ∈ L, ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ V_b b) ∧
      P.head hP ∈ F_b b ∧ P.getLast hP ∈ F_b b := by
    intro b hb
    have hdisjFK : Disjoint (F_b b) (K_b b) := by
      rw [Finset.disjoint_left]
      intro z hzF hzK
      rcases Finset.mem_insert.mp hzK with rfl | hzS
      · exact (mem_s2Set.mp hzF).1 (hLsub hb)
      · exact s2_ne_s1 (hne_b0 b hb).symm hzF hzS rfl
    have hjoin : ∀ u ∈ K_b b, ∀ y ∈ F_b b, G.Adj u y := fun u hu y hy => by
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact (s2_adj_right hy).symm
      · exact hS1.2.2.2.2.2.2.2 b hb u huS y hy
    exact block_one_pathCover G hdisjFK (by have := hFb_ge3 b hb; omega) (hα_Fb b hb)
      (s1Set_insert_clique hIind hImax (hLsub hb)) hjoin (Or.inl ⟨b, Finset.mem_insert_self b _⟩)
  obtain ⟨⟨y₁, hy₁F, y₂, hy₂F, hy12⟩, ⟨P_F, hPFne, hPFnd, hPFch, hPFcov, hPFh, hPFl⟩,
      ⟨P_F1, P_F2, hPF1ne, hPF2ne, hPF12nd, hPF1ch, hPF2ch, hPF12cov, hPF1h, hPF1l, hPF2h, hPF2l⟩⟩ :=
    multipartite_fan_covers G L hLne V_b F_b hVb_disj hF_cross h1block (fun h1 => by omega)
  have ⟨hPF1nd, hPF2nd, hdisj12⟩ := List.nodup_append.mp hPF12nd
  have hFsub : F ⊆ F_all := fun z hz => by
    obtain ⟨b, hb, hzF⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_left _ hzF⟩
  have hred := k3_module_fan_reduction G h3 H_A F_all F Finset.sdiff_disjoint
    (Finset.sdiff_union_of_subset (Finset.subset_univ _)) hFsub hHA2 hFall3 hHA_conn hmod
    hy₁F hy₂F hy12 P_F hPFne hPFnd hPFch hPFcov hPFh hPFl
    P_F1 P_F2 hPF1ne hPF2ne hPF1nd hPF2nd (fun x hx1 hx2 => hdisj12 x hx1 x hx2 rfl)
    hPF1ch hPF2ch (fun x => by simpa only [List.mem_append] using hPF12cov x) hPF1h hPF1l hPF2h hPF2l
  have hVcard_lt : (H_A ∪ {y₁, y₂}).card < Fintype.card α := by
    have hlt := hred.2.2.1
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at hlt
    exact hlt
  exact hred.2.2.2 (hmin (H_A ∪ {y₁, y₂}) hVcard_lt hred.2.1)

/-! ### Section 6: Subcase M2-IIb — 2-Cluster Star -/

/-- In a 2-Cluster Star (`r ≥ 3`, both colors nonempty in `⋃_{b ∈ L} S₂(a₀, b)`), `I_out = ∅`. -/
private lemma m2_twoCluster_no_Iout {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hconn : G.Connected) (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {a₀ : α} (ha₀I : a₀ ∈ I) {L_star : Finset α}
    (hLsub : L_star ⊆ I.erase a₀) (hL3 : 3 ≤ L_star.card)
    (hIout_le1 : ((I.erase a₀) \ L_star).card ≤ 1)
    (hB_ne : ∀ b ∈ L_star, (s2Set G I a₀ b).Nonempty)
    (hH₂_star : ∀ u v : α, (h2Graph G I).Adj u v → ∃ b ∈ L_star, ({u, v} : Finset α) = {a₀, b})
    {col : α → Bool}
    (hcol : ∀ b₁ ∈ L_star, ∀ b₂ ∈ L_star, b₁ ≠ b₂ →
      ∀ x ∈ s2Set G I a₀ b₁, ∀ y ∈ s2Set G I a₀ b₂, (G.Adj x y ↔ col x = col y))
    (hC1 : ∃ b ∈ L_star, ∃ x ∈ s2Set G I a₀ b, col x = true)
    (hC2 : ∃ b ∈ L_star, ∃ x ∈ s2Set G I a₀ b, col x = false) :
    (I.erase a₀) \ L_star = ∅ := by
  classical
  let Iout : Finset α := (I.erase a₀) \ L_star
  by_contra hne
  obtain ⟨c, hcOut⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hcI : c ∈ I := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hcOut).1
  have hca₀ : c ≠ a₀ := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hcOut).1
  have hc_notL : c ∉ L_star := (Finset.mem_sdiff.mp hcOut).2
  have hIout_eq : Iout = {c} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hcOut, fun d hd => Finset.card_le_one.mp hIout_le1 d hd c hcOut⟩
  have hLI : ∀ b ∈ L_star, b ∈ I := fun b hb => Finset.mem_of_mem_erase (hLsub hb)
  have hL_nea0 : ∀ b ∈ L_star, b ≠ a₀ := fun b hb => Finset.ne_of_mem_erase (hLsub hb)
  have hL_nec : ∀ b ∈ L_star, b ≠ c := fun b hb h => hc_notL (h ▸ hb)
  -- `c` is a pure `S₁`-leaf!
  have hc_pure : ∀ x : α, x ∉ I → G.Adj x c → indepNbhd G I x = {c} := by
    refine pureS1_of_no_h2_adj ht5 hIind hImax hle2 hcI (fun a hca => ?_)
    obtain ⟨b, hb, heq⟩ := hH₂_star c a hca
    have hcm : c ∈ ({a₀, b} : Finset α) := by rw [← heq]; exact Finset.mem_insert_self c {a}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcm
    rcases hcm with rfl | rfl
    · exact hca₀ rfl
    · exact hc_notL hb
  -- Find an edge `u_c ~ w` leaving `K_c := insert c (s1Set G I c)`.
  let Kc : Finset α := insert c (s1Set G I c)
  have ha₀_notKc : a₀ ∉ Kc := fun h => by
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hca₀ h1.symm
    · exact (mem_s1Set.mp h2).1 ha₀I
  obtain ⟨u, huKc, w, hw_notKc, huw⟩ :=
    exists_edge_of_connected_partition hconn (Finset.mem_insert_self c (s1Set G I c)) ha₀_notKc
  have hu : u ∈ s1Set G I c := by
    rcases Finset.mem_insert.mp huKc with rfl | huS
    · exfalso
      have hwI : w ∉ I := fun h => hIind hcI h huw.ne huw
      exact hw_notKc (Finset.mem_insert_of_mem (mem_s1Set.mpr ⟨hwI, hc_pure w hwI huw.symm⟩))
    · exact huS
  have huI := (mem_s1Set.mp hu).1
  have hwI : w ∉ I := fun h => by
    have hwc : w = c := by
      have hm : w ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨h, huw⟩
      rw [(mem_s1Set.mp hu).2, Finset.mem_singleton] at hm
      exact hm
    exact hw_notKc (by subst hwc; exact Finset.mem_insert_self w _)
  -- Step 1: `u` has NO edge to any `x ∈ S₂(a₀, i)` (`i ∈ L_star`).
  have hkill_opp : ∀ {i j x y : α}, i ∈ L_star → j ∈ L_star → i ≠ j →
      x ∈ s2Set G I a₀ i → y ∈ s2Set G I a₀ j → col x ≠ col y → G.Adj u x → False := by
    intro i j x y hi hj hij hx hy hcolxy hux
    have hnxy : ¬G.Adj x y := fun h => hcolxy ((hcol i hi j hj hij x hx y hy).mp h)
    have hxI := (mem_s2Set.mp hx).1
    have hyI := (mem_s2Set.mp hy).1
    have hiI := hLI i hi
    have hjI := hLI j hj
    by_cases huy : G.Adj u y
    · exact no_subdividedClaw6_of_tree_le_five ht5
        (s1_adj hu) hux huy (s2_adj_right hx) (s2_adj_right hy)
        hnxy
        (fun h => s2_not_adj_I hx hcI hca₀ (hL_nec i hi).symm h.symm)
        (fun h => s2_not_adj_I hy hcI hca₀ (hL_nec j hj).symm h.symm)
        (s1_not_adj_I hu hiI (hL_nec i hi)) (hIind hcI hiI (hL_nec i hi).symm)
        (s2_not_adj_I hy hiI (hL_nea0 i hi) hij)
        (s1_not_adj_I hu hjI (hL_nec j hj)) (hIind hcI hjI (hL_nec j hj).symm)
        (s2_not_adj_I hx hjI (hL_nea0 j hj) hij.symm) (hIind hiI hjI hij)
        (I_ne_S hcI hxI) (I_ne_S hcI hyI) (s2_ne_s2_of_not_mem (s2_comm hx) hy (hL_nea0 i hi) hij)
        (S_ne_I huI hiI) (hL_nec i hi).symm (S_ne_I hyI hiI)
        (S_ne_I huI hjI) (hL_nec j hj).symm (S_ne_I hxI hjI) hij
    · exact no_P6_of_tree_le_five ht5
        (s1_adj hu).symm hux (s2_adj_left hx) (s2_adj_left hy).symm (s2_adj_right hy)
        (fun h => s2_not_adj_I hx hcI hca₀ (hL_nec i hi).symm h.symm)
        (hIind hcI ha₀I hca₀)
        (fun h => s2_not_adj_I hy hcI hca₀ (hL_nec j hj).symm h.symm)
        (hIind hcI hjI (hL_nec j hj).symm)
        (s1_not_adj_I hu ha₀I hca₀.symm) huy (s1_not_adj_I hu hjI (hL_nec j hj))
        hnxy (s2_not_adj_I hx hjI (hL_nea0 j hj) hij.symm) (hIind ha₀I hjI (hL_nea0 j hj).symm)
        (I_ne_S hcI hxI) hca₀ (I_ne_S hcI hyI) (hL_nec j hj).symm
        (S_ne_I huI ha₀I) (s2_ne_s1 (hL_nea0 j hj).symm hy hu).symm (S_ne_I huI hjI)
        (s2_ne_s2_of_not_mem (s2_comm hx) hy (hL_nea0 i hi) hij) (S_ne_I hxI hjI) (hL_nea0 j hj).symm
  have hno_B : ∀ i ∈ L_star, ∀ x ∈ s2Set G I a₀ i, ¬G.Adj u x := by
    intro i hi x hx hux
    by_cases hex_opp : ∃ j ∈ L_star, j ≠ i ∧ ∃ y ∈ s2Set G I a₀ j, col y ≠ col x
    · obtain ⟨j, hj, hji, y, hy, hcolyx⟩ := hex_opp
      exact hkill_opp hi hj hji.symm hx hy hcolyx.symm hux
    · push Not at hex_opp
      -- Every other block has color `col x`, so some `x' ∈ B i` must have color `≠ col x`!
      have hex_x' : ∃ x' ∈ s2Set G I a₀ i, col x' ≠ col x := by
        cases hcx : col x
        · obtain ⟨b, hb, x', hx', hct⟩ := hC1
          by_cases hbi : b = i
          · subst hbi; exact ⟨x', hx', by simp [hct]⟩
          · have h1 := hex_opp b hb hbi x' hx'; simp [hcx, hct] at h1
        · obtain ⟨b, hb, x', hx', hcf⟩ := hC2
          by_cases hbi : b = i
          · subst hbi; exact ⟨x', hx', by simp [hcf]⟩
          · have h1 := hex_opp b hb hbi x' hx'; simp [hcx, hcf] at h1
      obtain ⟨x', hx', hcolx'⟩ := hex_x'
      have her_pos : 0 < (L_star.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
      obtain ⟨j, hj_er⟩ := Finset.card_pos.mp her_pos
      have hj : j ∈ L_star := Finset.mem_of_mem_erase hj_er
      have hji : j ≠ i := Finset.ne_of_mem_erase hj_er
      obtain ⟨y, hy⟩ := hB_ne j hj
      have hcol_yx : col y = col x := hex_opp j hj hji y hy
      have hxy : G.Adj x y := (hcol i hi j hj hji.symm x hx y hy).mpr hcol_yx.symm
      have huy : G.Adj u y := by
        by_contra hnuy
        have hxI := (mem_s2Set.mp hx).1
        have hyI := (mem_s2Set.mp hy).1
        have hiI := hLI i hi
        have hjI := hLI j hj
        exact no_subdividedClaw6_of_tree_le_five ht5
          (s2_adj_right hx) hux.symm hxy (s1_adj hu) (s2_adj_right hy)
          hnuy
          (fun h => s1_not_adj_I hu hiI (hL_nec i hi) h.symm)
          (fun h => s2_not_adj_I hy hiI (hL_nea0 i hi) hji.symm h.symm)
          (s2_not_adj_I hx hcI hca₀ (hL_nec i hi).symm) (hIind hiI hcI (hL_nec i hi))
          (s2_not_adj_I hy hcI hca₀ (hL_nec j hj).symm)
          (s2_not_adj_I hx hjI (hL_nea0 j hj) hji) (hIind hiI hjI hji.symm)
          (s1_not_adj_I hu hjI (hL_nec j hj)) (hIind hcI hjI (hL_nec j hj).symm)
          (I_ne_S hiI huI) (I_ne_S hiI hyI) (s2_ne_s1 (hL_nea0 j hj).symm hy hu).symm
          (S_ne_I hxI hcI) (hL_nec i hi) (S_ne_I hyI hcI)
          (S_ne_I hxI hjI) hji.symm (S_ne_I huI hjI) (hL_nec j hj).symm
      exact hkill_opp hj hi hji hy hx' (by rw [hcol_yx]; exact hcolx'.symm) huy
  -- Step 2: Classify `w ∉ I` (`w ∉ S₁(c)`, `w ∉ ⋃ B`).
  have h1 := (indepNbhd_card_bounds ht5 hIind hImax hwI).1
  have h2 := hle2 w hwI
  by_cases hw1 : (indepNbhd G I w).card = 1
  · obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hw1
    have haI := (mem_indepNbhd.mp (haEq.symm ▸ Finset.mem_singleton_self a)).1
    have hwS : w ∈ s1Set G I a := mem_s1Set.mpr ⟨hwI, haEq⟩
    by_cases ha0 : a = a₀
    · -- `w ∈ S₁(a₀)`: pick `i₁ ≠ i₂ ∈ L_star`, `y₁ ∈ B i₁, y₂ ∈ B i₂` with `col y₁ ≠ col y₂`.
      have hwS0 : w ∈ s1Set G I a₀ := ha0 ▸ hwS
      have hex_pair : ∃ i₁ ∈ L_star, ∃ i₂ ∈ L_star, i₁ ≠ i₂ ∧
          ∃ y₁ ∈ s2Set G I a₀ i₁, ∃ y₂ ∈ s2Set G I a₀ i₂, ¬G.Adj y₁ y₂ := by
        obtain ⟨b₁, hb₁, x₁, hx₁, hc1⟩ := hC1
        obtain ⟨b₂, hb₂, x₂, hx₂, hc2⟩ := hC2
        by_cases h12 : b₁ = b₂
        · subst h12
          have her_pos : 0 < (L_star.erase b₁).card := by rw [Finset.card_erase_of_mem hb₁]; omega
          obtain ⟨j, hj_er⟩ := Finset.card_pos.mp her_pos
          have hj := Finset.mem_of_mem_erase hj_er
          have hjb := Finset.ne_of_mem_erase hj_er
          obtain ⟨z, hz⟩ := hB_ne j hj
          cases hcz : col z
          · exact ⟨b₁, hb₁, j, hj, hjb.symm, x₁, hx₁, z, hz, fun h => by
              have := (hcol b₁ hb₁ j hj hjb.symm x₁ hx₁ z hz).mp h; simp [hc1, hcz] at this⟩
          · exact ⟨j, hj, b₁, hb₁, hjb, z, hz, x₂, hx₂, fun h => by
              have := (hcol j hj b₁ hb₁ hjb z hz x₂ hx₂).mp h; simp [hcz, hc2] at this⟩
        · exact ⟨b₁, hb₁, b₂, hb₂, h12, x₁, hx₁, x₂, hx₂, fun h => by
            have := (hcol b₁ hb₁ b₂ hb₂ h12 x₁ hx₁ x₂ hx₂).mp h; simp [hc1, hc2] at this⟩
      obtain ⟨i₁, hi₁, i₂, hi₂, hi12, y₁, hy₁, y₂, hy₂, hny12⟩ := hex_pair
      have hy₁I := (mem_s2Set.mp hy₁).1
      have hy₂I := (mem_s2Set.mp hy₂).1
      have hi₁I := hLI i₁ hi₁
      have hi₂I := hLI i₂ hi₂
      have hkill_miss : ∀ {j y : α}, j ∈ L_star → y ∈ s2Set G I a₀ j → ¬G.Adj w y → False := by
        intro j y hj hy hnwy
        have hyI := (mem_s2Set.mp hy).1
        have hjI := hLI j hj
        exact no_P6_of_tree_le_five ht5
          (s1_adj hu).symm huw (s1_adj hwS0) (s2_adj_left hy).symm (s2_adj_right hy)
          (fun h => s1_not_adj_I hwS0 hcI hca₀ h.symm) (hIind hcI ha₀I hca₀)
          (fun h => s2_not_adj_I hy hcI hca₀ (hL_nec j hj).symm h.symm)
          (hIind hcI hjI (hL_nec j hj).symm)
          (s1_not_adj_I hu ha₀I hca₀.symm) (hno_B j hj y hy) (s1_not_adj_I hu hjI (hL_nec j hj))
          hnwy (s1_not_adj_I hwS0 hjI (hL_nea0 j hj)) (hIind ha₀I hjI (hL_nea0 j hj).symm)
          (I_ne_S hcI hwI) hca₀ (I_ne_S hcI hyI) (hL_nec j hj).symm
          (S_ne_I huI ha₀I) (s2_ne_s1 (hL_nea0 j hj).symm hy hu).symm (S_ne_I huI hjI)
          (s2_ne_s1 (hL_nea0 j hj).symm hy hwS0).symm (S_ne_I hwI hjI) (hL_nea0 j hj).symm
      by_cases hwy1 : G.Adj w y₁
      · by_cases hwy2 : G.Adj w y₂
        · exact no_subdividedClaw6_of_tree_le_five ht5
            huw.symm hwy1 hwy2 (s2_adj_right hy₁) (s2_adj_right hy₂)
            hny12 (fun h => hno_B i₁ hi₁ y₁ hy₁ h) (fun h => hno_B i₂ hi₂ y₂ hy₂ h)
            (s1_not_adj_I hwS0 hi₁I (hL_nea0 i₁ hi₁)) (s1_not_adj_I hu hi₁I (hL_nec i₁ hi₁))
            (s2_not_adj_I hy₂ hi₁I (hL_nea0 i₁ hi₁) hi12)
            (s1_not_adj_I hwS0 hi₂I (hL_nea0 i₂ hi₂)) (s1_not_adj_I hu hi₂I (hL_nec i₂ hi₂))
            (s2_not_adj_I hy₁ hi₂I (hL_nea0 i₂ hi₂) hi12.symm) (hIind hi₁I hi₂I hi12)
            (s2_ne_s1 (hL_nea0 i₁ hi₁).symm hy₁ hu).symm (s2_ne_s1 (hL_nea0 i₂ hi₂).symm hy₂ hu).symm
            (s2_ne_s2_of_not_mem (s2_comm hy₁) hy₂ (hL_nea0 i₁ hi₁) hi12)
            (S_ne_I hwI hi₁I) (S_ne_I huI hi₁I) (S_ne_I hy₂I hi₁I)
            (S_ne_I hwI hi₂I) (S_ne_I huI hi₂I) (S_ne_I hy₁I hi₂I) hi12
        · exact hkill_miss hi₂ hy₂ hwy2
      · exact hkill_miss hi₁ hy₁ hwy1
    · -- `a ≠ a₀`: since `w ∉ Kc`, `a ≠ c`, so `a ∈ L_star`!
      have haL : a ∈ L_star := by
        by_contra ha_notL
        have haOut : a ∈ Iout := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ha0, haI⟩, ha_notL⟩
        rw [hIout_eq, Finset.mem_singleton] at haOut
        exact hw_notKc (Finset.mem_insert_of_mem (haOut ▸ hwS))
      obtain ⟨y₁, hy₁⟩ := hB_ne a haL
      have her_pos : 0 < (L_star.erase a).card := by rw [Finset.card_erase_of_mem haL]; omega
      obtain ⟨j, hj_er⟩ := Finset.card_pos.mp her_pos
      have hj := Finset.mem_of_mem_erase hj_er
      have hja := Finset.ne_of_mem_erase hj_er
      obtain ⟨y₂, hy₂⟩ := hB_ne j hj
      have hy₁I := (mem_s2Set.mp hy₁).1
      have hy₂I := (mem_s2Set.mp hy₂).1
      have hjI := hLI j hj
      by_cases hwy2 : G.Adj w y₂
      · exact no_subdividedClaw6_of_tree_le_five ht5
          (s1_adj hwS) huw.symm hwy2 (s1_adj hu) (s2_adj_right hy₂)
          (hno_B j hj y₂ hy₂)
          (fun h => s1_not_adj_I hu haI (hL_nec a haL) h.symm)
          (fun h => s2_not_adj_I hy₂ haI ha0 hja.symm h.symm)
          (s1_not_adj_I hwS hcI (hL_nec a haL).symm) (hIind haI hcI (hL_nec a haL))
          (s2_not_adj_I hy₂ hcI hca₀ (hL_nec j hj).symm)
          (s1_not_adj_I hwS hjI hja) (hIind haI hjI hja.symm)
          (s1_not_adj_I hu hjI (hL_nec j hj)) (hIind hcI hjI (hL_nec j hj).symm)
          (I_ne_S haI huI) (I_ne_S haI hy₂I) (s2_ne_s1 (hL_nea0 j hj).symm hy₂ hu).symm
          (S_ne_I hwI hcI) (hL_nec a haL) (S_ne_I hy₂I hcI)
          (S_ne_I hwI hjI) hja.symm (S_ne_I huI hjI) (hL_nec j hj).symm
      · by_cases hwy1 : G.Adj w y₁
        · by_cases hy12 : G.Adj y₁ y₂
          · exact no_P6_of_tree_le_five ht5
              (s1_adj hu).symm huw hwy1 hy12 (s2_adj_right hy₂)
              (fun h => s1_not_adj_I hwS hcI (hL_nec a haL).symm h.symm)
              (fun h => s2_not_adj_I hy₁ hcI hca₀ (hL_nec a haL).symm h.symm)
              (fun h => s2_not_adj_I hy₂ hcI hca₀ (hL_nec j hj).symm h.symm)
              (hIind hcI hjI (hL_nec j hj).symm)
              (hno_B a haL y₁ hy₁) (hno_B j hj y₂ hy₂) (s1_not_adj_I hu hjI (hL_nec j hj))
              hwy2 (s1_not_adj_I hwS hjI hja) (s2_not_adj_I hy₁ hjI (hL_nea0 j hj) hja)
              (I_ne_S hcI hwI) (I_ne_S hcI hy₁I) (I_ne_S hcI hy₂I) (hL_nec j hj).symm
              (s2_ne_s1 (hL_nea0 a haL).symm hy₁ hu).symm (s2_ne_s1 (hL_nea0 j hj).symm hy₂ hu).symm
              (S_ne_I huI hjI) (s2_ne_s1 (hL_nea0 j hj).symm hy₂ hwS).symm (S_ne_I hwI hjI) (S_ne_I hy₁I hjI)
          · exact no_P6_of_tree_le_five ht5
              (s1_adj hu).symm huw hwy1 (s2_adj_left hy₁) (s2_adj_left hy₂).symm
              (fun h => s1_not_adj_I hwS hcI (hL_nec a haL).symm h.symm)
              (fun h => s2_not_adj_I hy₁ hcI hca₀ (hL_nec a haL).symm h.symm)
              (hIind hcI ha₀I hca₀)
              (fun h => s2_not_adj_I hy₂ hcI hca₀ (hL_nec j hj).symm h.symm)
              (hno_B a haL y₁ hy₁) (s1_not_adj_I hu ha₀I hca₀.symm) (hno_B j hj y₂ hy₂)
              (s1_not_adj_I hwS ha₀I (Ne.symm ha0)) hwy2 hy12
              (I_ne_S hcI hwI) (I_ne_S hcI hy₁I) hca₀ (I_ne_S hcI hy₂I)
              (s2_ne_s1 (hL_nea0 a haL).symm hy₁ hu).symm (S_ne_I huI ha₀I)
              (s2_ne_s1 (hL_nea0 j hj).symm hy₂ hu).symm
              (S_ne_I hwI ha₀I) (s2_ne_s1 (hL_nea0 j hj).symm hy₂ hwS).symm
              (s2_ne_s2_of_not_mem (s2_comm hy₁) hy₂ ha0 hja.symm)
        · exact no_P6_of_tree_le_five ht5
            (s1_adj hu).symm huw (s1_adj hwS) (s2_adj_right hy₁).symm (s2_adj_left hy₁)
            (fun h => s1_not_adj_I hwS hcI (hL_nec a haL).symm h.symm)
            (hIind hcI haI (hL_nec a haL).symm)
            (fun h => s2_not_adj_I hy₁ hcI hca₀ (hL_nec a haL).symm h.symm)
            (hIind hcI ha₀I hca₀)
            (s1_not_adj_I hu haI (hL_nec a haL)) (hno_B a haL y₁ hy₁) (s1_not_adj_I hu ha₀I hca₀.symm)
            hwy1 (s1_not_adj_I hwS ha₀I (Ne.symm ha0)) (hIind haI ha₀I ha0)
            (I_ne_S hcI hwI) (hL_nec a haL).symm (I_ne_S hcI hy₁I) hca₀
            (S_ne_I huI haI) (s2_ne_s1 (hL_nea0 a haL).symm hy₁ hu).symm (S_ne_I huI ha₀I)
            (s2_ne_s1 (hL_nea0 a haL).symm hy₁ hwS).symm (S_ne_I hwI ha₀I) ha0
  · obtain ⟨p, q, hpq, hMeq⟩ := exists_pair_of_card_eq_two (show (indepNbhd G I w).card = 2 by omega)
    have hpI := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_self p {q})).1
    have hqI := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
    obtain ⟨b, hb, heq⟩ := hH₂_star p q ⟨hpI, hqI, hpq, w, hwI, hMeq⟩
    exact hno_B b hb w (mem_s2Set.mpr ⟨hwI, hMeq.trans heq⟩) huw

/-- In a 2-Cluster Star with `4 ≤ L_star.card`, there exist a majority color `c_maj`, two distinct
pure `c_maj`-blocks `b₁ ≠ b₂ ∈ L_star`, and an opposite-color vertex `x₄ ∈ S₂(a₀, b₄)` (`b₄ ∉ {b₁, b₂}`). -/
private lemma m2_twoCluster_pure_blocks {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {a₀ : α} {L_star : Finset α}
    (hLsub : L_star ⊆ I.erase a₀) (hL4 : 4 ≤ L_star.card)
    (hB_ne : ∀ b ∈ L_star, (s2Set G I a₀ b).Nonempty)
    {col : α → Bool}
    (hcol : ∀ b₁ ∈ L_star, ∀ b₂ ∈ L_star, b₁ ≠ b₂ →
      ∀ x ∈ s2Set G I a₀ b₁, ∀ y ∈ s2Set G I a₀ b₂, (G.Adj x y ↔ col x = col y))
    (hC1 : ∃ b ∈ L_star, ∃ x ∈ s2Set G I a₀ b, col x = true)
    (hC2 : ∃ b ∈ L_star, ∃ x ∈ s2Set G I a₀ b, col x = false) :
    ∃ (c_maj : Bool) (b₁ b₂ b₄ x₄ : α),
      b₁ ∈ L_star ∧ b₂ ∈ L_star ∧ b₄ ∈ L_star ∧
      b₁ ≠ b₂ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₄ ∧
      (∀ z ∈ s2Set G I a₀ b₁, col z = c_maj) ∧
      (∀ y ∈ s2Set G I a₀ b₂, col y = c_maj) ∧
      x₄ ∈ s2Set G I a₀ b₄ ∧ col x₄ ≠ c_maj := by
  classical
  have hLI : ∀ b ∈ L_star, b ∈ I := fun b hb => Finset.mem_of_mem_erase (hLsub hb)
  have hL_nea0 : ∀ b ∈ L_star, b ≠ a₀ := fun b hb => Finset.ne_of_mem_erase (hLsub hb)
  -- Split-block impossibility: if `B k` contains both colors, then one color does NOT appear outside `B k`!
  have hno_split_both : ∀ k ∈ L_star,
      (∃ x₁ ∈ s2Set G I a₀ k, col x₁ = true) → (∃ x₂ ∈ s2Set G I a₀ k, col x₂ = false) →
      (∀ m ∈ L_star, m ≠ k → ∀ z ∈ s2Set G I a₀ m, col z = true) ∨
      (∀ m ∈ L_star, m ≠ k → ∀ z ∈ s2Set G I a₀ m, col z = false) := by
    intro k hk ⟨x₁, hx₁, hcx1⟩ ⟨x₂, hx₂, hcx2⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨m₁, hm₁, hm1k, z₁, hz₁, hcz1⟩, ⟨m₂, hm₂, hm2k, z₂, hz₂, hcz2⟩⟩ := hnot
    -- `S_T := {m ∈ L_star.erase k | has true}`, `S_F := {m ∈ L_star.erase k | has false}`:
    -- since `|(L_star.erase k)| ≥ 3` and both are nonempty, there exist DISTINCT `i ≠ j` in `L_star.erase k`
    -- with `y₁ ∈ B i` (`true`) and `y₂ ∈ B j` (`false`)!
    have hex_ij : ∃ i ∈ L_star, ∃ j ∈ L_star, i ≠ k ∧ j ≠ k ∧ i ≠ j ∧
        ∃ y₁ ∈ s2Set G I a₀ i, ∃ y₂ ∈ s2Set G I a₀ j, col y₁ = true ∧ col y₂ = false := by
      by_cases hm12 : m₁ = m₂
      · subst hm12
        have her2 : 0 < ((L_star.erase k).erase m₁).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hm1k, hm₁⟩),
            Finset.card_erase_of_mem hk]
          omega
        obtain ⟨m₃, hm₃_er⟩ := Finset.card_pos.mp her2
        have hm31 : m₃ ≠ m₁ := Finset.ne_of_mem_erase hm₃_er
        have hm3k : m₃ ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm₃_er)
        have hm₃ : m₃ ∈ L_star := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm₃_er)
        obtain ⟨z₃, hz₃⟩ := hB_ne m₃ hm₃
        cases hcz3 : col z₃
        · exact ⟨m₁, hm₁, m₃, hm₃, hm1k, hm3k, hm31.symm, z₂, hz₂, z₃, hz₃,
            by revert hcz2; cases col z₂ <;> simp, hcz3⟩
        · exact ⟨m₃, hm₃, m₁, hm₁, hm3k, hm1k, hm31, z₃, hz₃, z₁, hz₁,
            hcz3, by revert hcz1; cases col z₁ <;> simp⟩
      · exact ⟨m₂, hm₂, m₁, hm₁, hm2k, hm1k, Ne.symm hm12, z₂, hz₂, z₁, hz₁,
          by revert hcz2; cases col z₂ <;> simp, by revert hcz1; cases col z₁ <;> simp⟩
    obtain ⟨i, hi, j, hj, hik, hjk, hij, y₁, hy₁, y₂, hy₂, hcy1, hcy2⟩ := hex_ij
    have hy₁x₁ : G.Adj y₁ x₁ := (hcol i hi k hk hik y₁ hy₁ x₁ hx₁).mpr (by rw [hcy1, hcx1])
    have hx₂y₂ : G.Adj x₂ y₂ := (hcol k hk j hj hjk.symm x₂ hx₂ y₂ hy₂).mpr (by rw [hcx2, hcy2])
    have hny1x2 : ¬G.Adj y₁ x₂ := fun h => by
      have := (hcol i hi k hk hik y₁ hy₁ x₂ hx₂).mp h; simp [hcy1, hcx2] at this
    have hnx1y2 : ¬G.Adj x₁ y₂ := fun h => by
      have := (hcol k hk j hj hjk.symm x₁ hx₁ y₂ hy₂).mp h; simp [hcx1, hcy2] at this
    have hny1y2 : ¬G.Adj y₁ y₂ := fun h => by
      have := (hcol i hi j hj hij y₁ hy₁ y₂ hy₂).mp h; simp [hcy1, hcy2] at this
    have hx₁I := (mem_s2Set.mp hx₁).1
    have hx₂I := (mem_s2Set.mp hx₂).1
    have hy₁I := (mem_s2Set.mp hy₁).1
    have hy₂I := (mem_s2Set.mp hy₂).1
    have hiI := hLI i hi
    have hjI := hLI j hj
    have hkI := hLI k hk
    have hx12_ne : x₁ ≠ x₂ := fun h => by rw [h, hcx2] at hcx1; simp at hcx1
    by_cases hx12 : G.Adj x₁ x₂
    · exact no_P6_of_tree_le_five ht5
        (s2_adj_right hy₁).symm hy₁x₁ hx12 hx₂y₂ (s2_adj_right hy₂)
        (fun h => s2_not_adj_I hx₁ hiI (hL_nea0 i hi) hik h.symm)
        (fun h => s2_not_adj_I hx₂ hiI (hL_nea0 i hi) hik h.symm)
        (fun h => s2_not_adj_I hy₂ hiI (hL_nea0 i hi) hij h.symm)
        (hIind hiI hjI hij)
        hny1x2 hny1y2 (s2_not_adj_I hy₁ hjI (hL_nea0 j hj) hij.symm)
        hnx1y2 (s2_not_adj_I hx₁ hjI (hL_nea0 j hj) hjk)
        (s2_not_adj_I hx₂ hjI (hL_nea0 j hj) hjk)
        (I_ne_S hiI hx₁I) (I_ne_S hiI hx₂I) (I_ne_S hiI hy₂I) hij
        (s2_ne_s2_of_not_mem (s2_comm hy₁) hx₂ (hL_nea0 i hi) hik)
        (s2_ne_s2_of_not_mem (s2_comm hy₁) hy₂ (hL_nea0 i hi) hij) (S_ne_I hy₁I hjI)
        (s2_ne_s2_of_not_mem (s2_comm hx₁) hy₂ (hL_nea0 k hk) hjk.symm) (S_ne_I hx₁I hjI) (S_ne_I hx₂I hjI)
    · exact no_P6_of_tree_le_five ht5
        (s2_adj_right hy₁).symm hy₁x₁ (s2_adj_right hx₁) (s2_adj_right hx₂).symm hx₂y₂
        (fun h => s2_not_adj_I hx₁ hiI (hL_nea0 i hi) hik h.symm)
        (hIind hiI hkI hik)
        (fun h => s2_not_adj_I hx₂ hiI (hL_nea0 i hi) hik h.symm)
        (fun h => s2_not_adj_I hy₂ hiI (hL_nea0 i hi) hij h.symm)
        (s2_not_adj_I hy₁ hkI (hL_nea0 k hk) hik.symm) hny1x2 hny1y2
        hx12 hnx1y2 (fun h => s2_not_adj_I hy₂ hkI (hL_nea0 k hk) hjk.symm h.symm)
        (I_ne_S hiI hx₁I) hik (I_ne_S hiI hx₂I) (I_ne_S hiI hy₂I)
        (S_ne_I hy₁I hkI) (s2_ne_s2_of_not_mem (s2_comm hy₁) hx₂ (hL_nea0 i hi) hik)
        (s2_ne_s2_of_not_mem (s2_comm hy₁) hy₂ (hL_nea0 i hi) hij)
        hx12_ne (s2_ne_s2_of_not_mem (s2_comm hx₁) hy₂ (hL_nea0 k hk) hjk.symm) (I_ne_S hkI hy₂I)
  by_cases hsplit : ∃ k ∈ L_star, (∃ x₁ ∈ s2Set G I a₀ k, col x₁ = true) ∧ (∃ x₂ ∈ s2Set G I a₀ k, col x₂ = false)
  · obtain ⟨k, hk, hx1, hx2⟩ := hsplit
    have her2 : 1 < (L_star.erase k).card := by rw [Finset.card_erase_of_mem hk]; omega
    obtain ⟨b₁, hb₁_er, b₂, hb₂_er, hb12⟩ := Finset.one_lt_card.mp her2
    have hb₁ := Finset.mem_of_mem_erase hb₁_er
    have hb₂ := Finset.mem_of_mem_erase hb₂_er
    have hb1k := Finset.ne_of_mem_erase hb₁_er
    have hb2k := Finset.ne_of_mem_erase hb₂_er
    rcases hno_split_both k hk hx1 hx2 with hallT | hallF
    · obtain ⟨x₄, hx₄, hcx4⟩ := hx2
      exact ⟨true, b₁, b₂, k, x₄, hb₁, hb₂, hk, hb12, hb1k, hb2k,
        hallT b₁ hb₁ hb1k, hallT b₂ hb₂ hb2k, hx₄, by simp [hcx4]⟩
    · obtain ⟨x₄, hx₄, hcx4⟩ := hx1
      exact ⟨false, b₁, b₂, k, x₄, hb₁, hb₂, hk, hb12, hb1k, hb2k,
        hallF b₁ hb₁ hb1k, hallF b₂ hb₂ hb2k, hx₄, by simp [hcx4]⟩
  · push Not at hsplit
    -- Every block `b ∈ L_star` is pure `true` or pure `false`!
    let LT := L_star.filter (fun b => ∀ z ∈ s2Set G I a₀ b, col z = true)
    let LF := L_star.filter (fun b => ∀ z ∈ s2Set G I a₀ b, col z = false)
    have hdisjTF : Disjoint LT LF := Finset.disjoint_left.mpr fun b hT hF => by
      obtain ⟨z, hz⟩ := hB_ne b (Finset.mem_filter.mp hT).1
      have h1 := (Finset.mem_filter.mp hT).2 z hz
      have h2 := (Finset.mem_filter.mp hF).2 z hz
      rw [h1] at h2; simp at h2
    have hunionTF : LT ∪ LF = L_star := by
      ext b; simp only [Finset.mem_union, LT, LF, Finset.mem_filter]
      constructor
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      · intro hb
        by_cases hexT : ∃ z ∈ s2Set G I a₀ b, col z = true
        · left; refine ⟨hb, fun z hz => ?_⟩
          have hnf := hsplit b hb hexT z hz
          revert hnf; cases col z <;> simp
        · right; push Not at hexT
          refine ⟨hb, fun z hz => ?_⟩
          have hnt := hexT z hz
          revert hnt; cases col z <;> simp
    have hLTne : LT.Nonempty := by
      obtain ⟨b, hb, x, hx, hcx⟩ := hC1
      refine ⟨b, Finset.mem_filter.mpr ⟨hb, fun z hz => ?_⟩⟩
      have hnf := hsplit b hb ⟨x, hx, hcx⟩ z hz
      revert hnf; cases col z <;> simp
    have hLFne : LF.Nonempty := by
      obtain ⟨b, hb, x, hx, hcx⟩ := hC2
      refine ⟨b, Finset.mem_filter.mpr ⟨hb, fun z hz => ?_⟩⟩
      by_contra hnt
      have hzt : col z = true := by revert hnt; cases col z <;> simp
      exact hsplit b hb ⟨z, hz, hzt⟩ x hx hcx
    have hsum : LT.card + LF.card = L_star.card := by
      rw [← Finset.card_union_of_disjoint hdisjTF, hunionTF]
    by_cases hT2 : 2 ≤ LT.card
    · obtain ⟨b₁, hb₁T, b₂, hb₂T, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < LT.card)
      obtain ⟨b₄, hb₄F⟩ := hLFne
      have hb₁ := (Finset.mem_filter.mp hb₁T).1
      have hb₂ := (Finset.mem_filter.mp hb₂T).1
      have hb₄ := (Finset.mem_filter.mp hb₄F).1
      obtain ⟨x₄, hx₄⟩ := hB_ne b₄ hb₄
      have hb14 : b₁ ≠ b₄ := fun h => by subst h; exact Finset.disjoint_left.mp hdisjTF hb₁T hb₄F
      have hb24 : b₂ ≠ b₄ := fun h => by subst h; exact Finset.disjoint_left.mp hdisjTF hb₂T hb₄F
      exact ⟨true, b₁, b₂, b₄, x₄, hb₁, hb₂, hb₄, hb12, hb14, hb24,
        (Finset.mem_filter.mp hb₁T).2, (Finset.mem_filter.mp hb₂T).2,
        hx₄, by simp [(Finset.mem_filter.mp hb₄F).2 x₄ hx₄]⟩
    · have hF2 : 2 ≤ LF.card := by omega
      obtain ⟨b₁, hb₁F, b₂, hb₂F, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < LF.card)
      obtain ⟨b₄, hb₄T⟩ := hLTne
      have hb₁ := (Finset.mem_filter.mp hb₁F).1
      have hb₂ := (Finset.mem_filter.mp hb₂F).1
      have hb₄ := (Finset.mem_filter.mp hb₄T).1
      obtain ⟨x₄, hx₄⟩ := hB_ne b₄ hb₄
      have hb14 : b₁ ≠ b₄ := fun h => by subst h; exact Finset.disjoint_right.mp hdisjTF hb₁F hb₄T
      have hb24 : b₂ ≠ b₄ := fun h => by subst h; exact Finset.disjoint_right.mp hdisjTF hb₂F hb₄T
      exact ⟨false, b₁, b₂, b₄, x₄, hb₁, hb₂, hb₄, hb12, hb14, hb24,
        (Finset.mem_filter.mp hb₁F).2, (Finset.mem_filter.mp hb₂F).2,
        hx₄, by simp [(Finset.mem_filter.mp hb₄T).2 x₄ hx₄]⟩

/-- Basic `S₁(b₁)` isolation & completeness properties for a pure `c_maj`-block `b₁` (reused for
both `(b₁, b₂, b₄)` and `(b₂, b₁, b₄)`). -/
private lemma m2_twoCluster_s1_basic {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {a₀ : α} (ha₀I : a₀ ∈ I) {L_star : Finset α}
    (hLsub : L_star ⊆ I.erase a₀)
    (hB_ne : ∀ b ∈ L_star, (s2Set G I a₀ b).Nonempty)
    {col : α → Bool}
    (hcol : ∀ b₁ ∈ L_star, ∀ b₂ ∈ L_star, b₁ ≠ b₂ →
      ∀ x ∈ s2Set G I a₀ b₁, ∀ y ∈ s2Set G I a₀ b₂, (G.Adj x y ↔ col x = col y))
    {c_maj : Bool} {b₁ b₂ b₄ x₄ : α}
    (hb₁ : b₁ ∈ L_star) (hb₂ : b₂ ∈ L_star) (hb₄ : b₄ ∈ L_star)
    (hb12 : b₁ ≠ b₂) (hb14 : b₁ ≠ b₄) (hb24 : b₂ ≠ b₄)
    (hpure1 : ∀ z ∈ s2Set G I a₀ b₁, col z = c_maj)
    (hpure2 : ∀ y ∈ s2Set G I a₀ b₂, col y = c_maj)
    (hx₄ : x₄ ∈ s2Set G I a₀ b₄) (hcolx4 : col x₄ ≠ c_maj) :
    (∀ u ∈ s1Set G I b₁, ∀ j ∈ L_star, j ≠ b₁ → ∀ x ∈ s2Set G I a₀ j, col x ≠ c_maj → ¬G.Adj u x) ∧
    (∀ u ∈ s1Set G I b₁, ∀ j ∈ L_star, j ≠ b₁ → ∀ y ∈ s2Set G I a₀ j, col y = c_maj → ¬G.Adj u y) ∧
    (∀ u ∈ s1Set G I b₁, ∀ z ∈ s2Set G I a₀ b₁, G.Adj u z) ∧
    (∀ u ∈ s1Set G I b₁, ∀ v ∈ s1Set G I a₀, ¬G.Adj u v) := by
  have hLI : ∀ b ∈ L_star, b ∈ I := fun b hb => Finset.mem_of_mem_erase (hLsub hb)
  have hL_nea0 : ∀ b ∈ L_star, b ≠ a₀ := fun b hb => Finset.ne_of_mem_erase (hLsub hb)
  have hb₁I := hLI b₁ hb₁
  have hb₂I := hLI b₂ hb₂
  have hb₄I := hLI b₄ hb₄
  have hx₄I := (mem_s2Set.mp hx₄).1
  -- (a) `u ∈ S₁(b₁)` misses every opposite-color `x ∈ B j` (`j ≠ b₁`).
  have ha : ∀ u ∈ s1Set G I b₁, ∀ j ∈ L_star, j ≠ b₁ → ∀ x ∈ s2Set G I a₀ j, col x ≠ c_maj → ¬G.Adj u x := by
    intro u hu j hj hjb1 x hx hcolx hux
    have hjb2 : j ≠ b₂ := fun h => hcolx (hpure2 x (h ▸ hx))
    obtain ⟨z, hz⟩ := hB_ne b₁ hb₁
    obtain ⟨y₂, hy₂⟩ := hB_ne b₂ hb₂
    have hzy2 : G.Adj z y₂ := (hcol b₁ hb₁ b₂ hb₂ hb12 z hz y₂ hy₂).mpr (by rw [hpure1 z hz, hpure2 y₂ hy₂])
    have hnxz : ¬G.Adj x z := fun h => hcolx ((hcol j hj b₁ hb₁ hjb1 x hx z hz).mp h |>.trans (hpure1 z hz))
    have hnxy2 : ¬G.Adj x y₂ := fun h => hcolx ((hcol j hj b₂ hb₂ hjb2 x hx y₂ hy₂).mp h |>.trans (hpure2 y₂ hy₂))
    have huI := (mem_s1Set.mp hu).1
    have hxI := (mem_s2Set.mp hx).1
    have hzI := (mem_s2Set.mp hz).1
    have hy₂I := (mem_s2Set.mp hy₂).1
    have hjI := hLI j hj
    by_cases huy2 : G.Adj u y₂
    · exact no_subdividedClaw6_of_tree_le_five ht5
        (s1_adj hu) hux huy2 (s2_adj_right hx) (s2_adj_right hy₂)
        hnxy2
        (fun h => s2_not_adj_I hx hb₁I (hL_nea0 b₁ hb₁) hjb1.symm h.symm)
        (fun h => s2_not_adj_I hy₂ hb₁I (hL_nea0 b₁ hb₁) hb12 h.symm)
        (s1_not_adj_I hu hjI hjb1) (hIind hb₁I hjI hjb1.symm)
        (s2_not_adj_I hy₂ hjI (hL_nea0 j hj) hjb2)
        (s1_not_adj_I hu hb₂I hb12.symm) (hIind hb₁I hb₂I hb12)
        (s2_not_adj_I hx hb₂I (hL_nea0 b₂ hb₂) hjb2.symm) (hIind hjI hb₂I hjb2)
        (I_ne_S hb₁I hxI) (I_ne_S hb₁I hy₂I) (s2_ne_s2_of_not_mem (s2_comm hx) hy₂ (hL_nea0 j hj) hjb2)
        (S_ne_I huI hjI) hjb1.symm (S_ne_I hy₂I hjI)
        (S_ne_I huI hb₂I) hb12 (S_ne_I hxI hb₂I) hjb2
    · by_cases huz : G.Adj u z
      · exact no_P6_of_tree_le_five ht5
          (s2_adj_right hx).symm hux.symm huz hzy2 (s2_adj_right hy₂)
          (fun h => s1_not_adj_I hu hjI hjb1 h.symm)
          (fun h => s2_not_adj_I hz hjI (hL_nea0 j hj) hjb1 h.symm)
          (fun h => s2_not_adj_I hy₂ hjI (hL_nea0 j hj) hjb2 h.symm)
          (hIind hjI hb₂I hjb2)
          hnxz hnxy2 (s2_not_adj_I hx hb₂I (hL_nea0 b₂ hb₂) hjb2.symm)
          huy2 (s1_not_adj_I hu hb₂I hb12.symm) (s2_not_adj_I hz hb₂I (hL_nea0 b₂ hb₂) hb12.symm)
          (I_ne_S hjI huI) (I_ne_S hjI hzI) (I_ne_S hjI hy₂I) hjb2
          (s2_ne_s2_of_not_mem (s2_comm hx) hz (hL_nea0 j hj) hjb1)
          (s2_ne_s2_of_not_mem (s2_comm hx) hy₂ (hL_nea0 j hj) hjb2) (S_ne_I hxI hb₂I)
          (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hu).symm (S_ne_I huI hb₂I) (S_ne_I hzI hb₂I)
      · exact no_P6_of_tree_le_five ht5
          (s2_adj_right hx).symm hux.symm (s1_adj hu) (s2_adj_right hz).symm hzy2
          (fun h => s1_not_adj_I hu hjI hjb1 h.symm)
          (hIind hjI hb₁I hjb1)
          (fun h => s2_not_adj_I hz hjI (hL_nea0 j hj) hjb1 h.symm)
          (fun h => s2_not_adj_I hy₂ hjI (hL_nea0 j hj) hjb2 h.symm)
          (s2_not_adj_I hx hb₁I (hL_nea0 b₁ hb₁) hjb1.symm) hnxz hnxy2
          huz huy2 (fun h => s2_not_adj_I hy₂ hb₁I (hL_nea0 b₁ hb₁) hb12 h.symm)
          (I_ne_S hjI huI) hjb1 (I_ne_S hjI hzI) (I_ne_S hjI hy₂I)
          (S_ne_I hxI hb₁I) (s2_ne_s2_of_not_mem (s2_comm hx) hz (hL_nea0 j hj) hjb1)
          (s2_ne_s2_of_not_mem (s2_comm hx) hy₂ (hL_nea0 j hj) hjb2)
          (s2_ne_s1 (hL_nea0 b₁ hb₁).symm hz hu).symm (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hu).symm
          (I_ne_S hb₁I hy₂I)
  -- (b) `u ∈ S₁(b₁)` misses every same-color `y ∈ B j` (`j ≠ b₁`).
  -- First prove for `j ≠ b₄` via `{y; j, u - b₁, a₀ - x₄}`, then for `j = b₄` via `{y; b₄, u - b₁, y₂ - b₂}`!
  have hb_ne4 : ∀ u ∈ s1Set G I b₁, ∀ j ∈ L_star, j ≠ b₁ → j ≠ b₄ →
      ∀ y ∈ s2Set G I a₀ j, col y = c_maj → ¬G.Adj u y := by
    intro u hu j hj hjb1 hjb4 y hy hcoly huy
    have hnyx4 : ¬G.Adj y x₄ := fun h => hcolx4 ((hcol j hj b₄ hb₄ hjb4 y hy x₄ hx₄).mp h |>.symm.trans hcoly)
    have huI := (mem_s1Set.mp hu).1
    have hyI := (mem_s2Set.mp hy).1
    have hjI := hLI j hj
    exact no_subdividedClaw6_of_tree_le_five ht5
      (s2_adj_right hy) huy.symm (s2_adj_left hy) (s1_adj hu) (s2_adj_left hx₄).symm
      (s1_not_adj_I hu ha₀I (hL_nea0 b₁ hb₁).symm)
      (fun h => s1_not_adj_I hu hjI hjb1 h.symm)
      (hIind hjI ha₀I (hL_nea0 j hj))
      (s2_not_adj_I hy hb₁I (hL_nea0 b₁ hb₁) hjb1.symm) (hIind hjI hb₁I hjb1)
      (hIind ha₀I hb₁I (hL_nea0 b₁ hb₁).symm)
      hnyx4 (fun h => s2_not_adj_I hx₄ hjI (hL_nea0 j hj) hjb4 h.symm)
      (ha u hu b₄ hb₄ hb14.symm x₄ hx₄ hcolx4)
      (fun h => s2_not_adj_I hx₄ hb₁I (hL_nea0 b₁ hb₁) hb14 h.symm)
      (I_ne_S hjI huI) (hL_nea0 j hj) (S_ne_I huI ha₀I)
      (S_ne_I hyI hb₁I) hjb1 (hL_nea0 b₁ hb₁).symm
      (s2_ne_s2_of_not_mem (s2_comm hy) hx₄ (hL_nea0 j hj) hjb4) (I_ne_S hjI hx₄I)
      (s2_ne_s1 (hL_nea0 b₄ hb₄).symm hx₄ hu).symm (I_ne_S hb₁I hx₄I)
  have hb : ∀ u ∈ s1Set G I b₁, ∀ j ∈ L_star, j ≠ b₁ → ∀ y ∈ s2Set G I a₀ j, col y = c_maj → ¬G.Adj u y := by
    intro u hu j hj hjb1 y hy hcoly huy
    by_cases hjb4 : j = b₄
    · subst j
      obtain ⟨y₂, hy₂⟩ := hB_ne b₂ hb₂
      have hyy2 : G.Adj y y₂ := (hcol b₄ hb₄ b₂ hb₂ hb24.symm y hy y₂ hy₂).mpr (by rw [hcoly, hpure2 y₂ hy₂])
      have hnuy2 : ¬G.Adj u y₂ := hb_ne4 u hu b₂ hb₂ hb12.symm hb24 y₂ hy₂ (hpure2 y₂ hy₂)
      have huI := (mem_s1Set.mp hu).1
      have hyI := (mem_s2Set.mp hy).1
      have hy₂I := (mem_s2Set.mp hy₂).1
      exact no_subdividedClaw6_of_tree_le_five ht5
        (s2_adj_right hy) huy.symm hyy2 (s1_adj hu) (s2_adj_right hy₂)
        hnuy2
        (fun h => s1_not_adj_I hu hb₄I hb14.symm h.symm)
        (fun h => s2_not_adj_I hy₂ hb₄I (hL_nea0 b₄ hb₄) hb24.symm h.symm)
        (s2_not_adj_I hy hb₁I (hL_nea0 b₁ hb₁) hb14) (hIind hb₄I hb₁I hb14.symm)
        (s2_not_adj_I hy₂ hb₁I (hL_nea0 b₁ hb₁) hb12)
        (s2_not_adj_I hy hb₂I (hL_nea0 b₂ hb₂) hb24) (hIind hb₄I hb₂I hb24.symm)
        (s1_not_adj_I hu hb₂I hb12.symm) (hIind hb₁I hb₂I hb12)
        (I_ne_S hb₄I huI) (I_ne_S hb₄I hy₂I) (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hu).symm
        (S_ne_I hyI hb₁I) hb14.symm (S_ne_I hy₂I hb₁I)
        (S_ne_I hyI hb₂I) hb24.symm (S_ne_I huI hb₂I) hb12
    · exact hb_ne4 u hu j hj hjb1 hjb4 y hy hcoly huy
  -- (c) `u ∈ S₁(b₁)` sees every `z ∈ B b₁`.
  have hc : ∀ u ∈ s1Set G I b₁, ∀ z ∈ s2Set G I a₀ b₁, G.Adj u z := by
    intro u hu z hz
    by_contra hnuz
    have hnzx4 : ¬G.Adj z x₄ := fun h => hcolx4 ((hcol b₁ hb₁ b₄ hb₄ hb14 z hz x₄ hx₄).mp h |>.symm.trans (hpure1 z hz))
    have huI := (mem_s1Set.mp hu).1
    have hzI := (mem_s2Set.mp hz).1
    exact no_P6_of_tree_le_five ht5
      (s1_adj hu) (s2_adj_right hz).symm (s2_adj_left hz) (s2_adj_left hx₄).symm (s2_adj_right hx₄)
      hnuz (s1_not_adj_I hu ha₀I (hL_nea0 b₁ hb₁).symm)
      (ha u hu b₄ hb₄ hb14.symm x₄ hx₄ hcolx4) (s1_not_adj_I hu hb₄I hb14.symm)
      (hIind hb₁I ha₀I (hL_nea0 b₁ hb₁))
      (fun h => s2_not_adj_I hx₄ hb₁I (hL_nea0 b₁ hb₁) hb14 h.symm) (hIind hb₁I hb₄I hb14)
      hnzx4 (s2_not_adj_I hz hb₄I (hL_nea0 b₄ hb₄) hb14.symm) (hIind ha₀I hb₄I (hL_nea0 b₄ hb₄).symm)
      (s2_ne_s1 (hL_nea0 b₁ hb₁).symm hz hu).symm (S_ne_I huI ha₀I)
      (s2_ne_s1 (hL_nea0 b₄ hb₄).symm hx₄ hu).symm (S_ne_I huI hb₄I)
      (hL_nea0 b₁ hb₁) (I_ne_S hb₁I hx₄I) hb14
      (s2_ne_s2_of_not_mem (s2_comm hz) hx₄ (hL_nea0 b₁ hb₁) hb14) (S_ne_I hzI hb₄I) (hL_nea0 b₄ hb₄).symm
  -- (d) `u ∈ S₁(b₁)` misses every `v ∈ S₁(a₀)`.
  have hd : ∀ u ∈ s1Set G I b₁, ∀ v ∈ s1Set G I a₀, ¬G.Adj u v := by
    intro u hu v hv huv
    obtain ⟨y₂, hy₂⟩ := hB_ne b₂ hb₂
    have hny2x4 : ¬G.Adj y₂ x₄ := fun h => hcolx4 ((hcol b₂ hb₂ b₄ hb₄ hb24 y₂ hy₂ x₄ hx₄).mp h |>.symm.trans (hpure2 y₂ hy₂))
    have huI := (mem_s1Set.mp hu).1
    have hvI := (mem_s1Set.mp hv).1
    have hy₂I := (mem_s2Set.mp hy₂).1
    by_cases hvx4 : G.Adj v x₄
    · by_cases hvy2 : G.Adj v y₂
      · exact no_subdividedClaw6_of_tree_le_five ht5
          huv.symm hvy2 hvx4 (s2_adj_right hy₂) (s2_adj_right hx₄)
          hny2x4 (hb u hu b₂ hb₂ hb12.symm y₂ hy₂ (hpure2 y₂ hy₂))
          (ha u hu b₄ hb₄ hb14.symm x₄ hx₄ hcolx4)
          (s1_not_adj_I hv hb₂I (hL_nea0 b₂ hb₂)) (s1_not_adj_I hu hb₂I hb12.symm)
          (s2_not_adj_I hx₄ hb₂I (hL_nea0 b₂ hb₂) hb24)
          (s1_not_adj_I hv hb₄I (hL_nea0 b₄ hb₄)) (s1_not_adj_I hu hb₄I hb14.symm)
          (s2_not_adj_I hy₂ hb₄I (hL_nea0 b₄ hb₄) hb24.symm) (hIind hb₂I hb₄I hb24)
          (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hu).symm (s2_ne_s1 (hL_nea0 b₄ hb₄).symm hx₄ hu).symm
          (s2_ne_s2_of_not_mem (s2_comm hy₂) hx₄ (hL_nea0 b₂ hb₂) hb24)
          (S_ne_I hvI hb₂I) (S_ne_I huI hb₂I) (S_ne_I hx₄I hb₂I)
          (S_ne_I hvI hb₄I) (S_ne_I huI hb₄I) (S_ne_I hy₂I hb₄I) hb24
      · exact no_P6_of_tree_le_five ht5
          (s1_adj hu).symm huv (s1_adj hv) (s2_adj_left hy₂).symm (s2_adj_right hy₂)
          (fun h => s1_not_adj_I hv hb₁I (hL_nea0 b₁ hb₁) h.symm)
          (hIind hb₁I ha₀I (hL_nea0 b₁ hb₁))
          (fun h => s2_not_adj_I hy₂ hb₁I (hL_nea0 b₁ hb₁) hb12 h.symm) (hIind hb₁I hb₂I hb12)
          (s1_not_adj_I hu ha₀I (hL_nea0 b₁ hb₁).symm)
          (hb u hu b₂ hb₂ hb12.symm y₂ hy₂ (hpure2 y₂ hy₂)) (s1_not_adj_I hu hb₂I hb12.symm)
          hvy2 (s1_not_adj_I hv hb₂I (hL_nea0 b₂ hb₂)) (hIind ha₀I hb₂I (hL_nea0 b₂ hb₂).symm)
          (I_ne_S hb₁I hvI) (hL_nea0 b₁ hb₁) (I_ne_S hb₁I hy₂I) hb12
          (S_ne_I huI ha₀I) (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hu).symm (S_ne_I huI hb₂I)
          (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hv).symm (S_ne_I hvI hb₂I) (hL_nea0 b₂ hb₂).symm
    · exact no_P6_of_tree_le_five ht5
        (s1_adj hu).symm huv (s1_adj hv) (s2_adj_left hx₄).symm (s2_adj_right hx₄)
        (fun h => s1_not_adj_I hv hb₁I (hL_nea0 b₁ hb₁) h.symm)
        (hIind hb₁I ha₀I (hL_nea0 b₁ hb₁))
        (fun h => s2_not_adj_I hx₄ hb₁I (hL_nea0 b₁ hb₁) hb14 h.symm) (hIind hb₁I hb₄I hb14)
        (s1_not_adj_I hu ha₀I (hL_nea0 b₁ hb₁).symm)
        (ha u hu b₄ hb₄ hb14.symm x₄ hx₄ hcolx4) (s1_not_adj_I hu hb₄I hb14.symm)
        hvx4 (s1_not_adj_I hv hb₄I (hL_nea0 b₄ hb₄)) (hIind ha₀I hb₄I (hL_nea0 b₄ hb₄).symm)
        (I_ne_S hb₁I hvI) (hL_nea0 b₁ hb₁) (I_ne_S hb₁I hx₄I) hb14
        (S_ne_I huI ha₀I) (s2_ne_s1 (hL_nea0 b₄ hb₄).symm hx₄ hu).symm (S_ne_I huI hb₄I)
        (s2_ne_s1 (hL_nea0 b₄ hb₄).symm hx₄ hv).symm (S_ne_I hvI hb₄I) (hL_nea0 b₄ hb₄).symm
  exact ⟨ha, hb, hc, hd⟩

/-- **Subcase M2-IIb (`2-Cluster Star`)**: reduces pure block `B b₁ ∪ {b₁} ∪ S₁(b₁)` via
`block_one_and_two_pathCover` + `k3_module_fan_reduction`. -/
private lemma m2_twoCluster_star_hasHamiltonianPath {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h3 : 3 ≤ vertexConnectivity G) (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) → HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI5 : 5 ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {a₀ : α} (ha₀I : a₀ ∈ I) {L_star : Finset α}
    (hLsub : L_star ⊆ I.erase a₀) (hL3 : 3 ≤ L_star.card)
    (hIout_le1 : ((I.erase a₀) \ L_star).card ≤ 1)
    (hB_ne : ∀ b ∈ L_star, (s2Set G I a₀ b).Nonempty)
    (hH₂_star : ∀ u v : α, (h2Graph G I).Adj u v → ∃ b ∈ L_star, ({u, v} : Finset α) = {a₀, b})
    {col : α → Bool}
    (hcol : ∀ b₁ ∈ L_star, ∀ b₂ ∈ L_star, b₁ ≠ b₂ →
      ∀ x ∈ s2Set G I a₀ b₁, ∀ y ∈ s2Set G I a₀ b₂, (G.Adj x y ↔ col x = col y))
    (hC1 : ∃ b ∈ L_star, ∃ x ∈ s2Set G I a₀ b, col x = true)
    (hC2 : ∃ b ∈ L_star, ∃ x ∈ s2Set G I a₀ b, col x = false) :
    HasHamiltonianPath G := by
  classical
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Step 1: `I_out = ∅`, hence `I = insert a₀ L_star` and `4 ≤ L_star.card`!
  have hIout_emp : (I.erase a₀) \ L_star = ∅ :=
    m2_twoCluster_no_Iout hconn ht5 hIind hImax hle2 ha₀I hLsub hL3 hIout_le1 hB_ne hH₂_star hcol hC1 hC2
  have hL_eq_er : L_star = I.erase a₀ :=
    Finset.Subset.antisymm hLsub (Finset.sdiff_eq_empty_iff_subset.mp hIout_emp)
  have hI_eq : I = insert a₀ L_star := by rw [hL_eq_er, Finset.insert_erase ha₀I]
  have hL4 : 4 ≤ L_star.card := by rw [hL_eq_er, Finset.card_erase_of_mem ha₀I]; omega
  have hLI : ∀ b ∈ L_star, b ∈ I := fun b hb => Finset.mem_of_mem_erase (hLsub hb)
  have hL_nea0 : ∀ b ∈ L_star, b ≠ a₀ := fun b hb => Finset.ne_of_mem_erase (hLsub hb)
  -- Step 2: Obtain pure majority blocks `b₁, b₂` and opposite-color `x₄ ∈ B b₄`.
  obtain ⟨c_maj, b₁, b₂, b₄, x₄, hb₁, hb₂, hb₄, hb12, hb14, hb24, hpure1, hpure2, hx₄, hcolx4⟩ :=
    m2_twoCluster_pure_blocks ht5 hIind hLsub hL4 hB_ne hcol hC1 hC2
  have hb₁I := hLI b₁ hb₁
  have hb₂I := hLI b₂ hb₂
  have hb₄I := hLI b₄ hb₄
  have hx₄I := (mem_s2Set.mp hx₄).1
  have hS1_b1 := m2_twoCluster_s1_basic ht5 hIind ha₀I hLsub hB_ne hcol
    hb₁ hb₂ hb₄ hb12 hb14 hb24 hpure1 hpure2 hx₄ hcolx4
  have hS1_b2 := m2_twoCluster_s1_basic ht5 hIind ha₀I hLsub hB_ne hcol
    hb₂ hb₁ hb₄ hb12.symm hb24 hb14 hpure2 hpure1 hx₄ hcolx4
  -- Classify every `v ∉ I`.
  have hclass : ∀ v : α, v ∉ I →
      v ∈ s1Set G I a₀ ∨ (∃ j ∈ L_star, v ∈ s1Set G I j) ∨ (∃ j ∈ L_star, v ∈ s2Set G I a₀ j) := by
    intro v hvI
    have h1 := (indepNbhd_card_bounds ht5 hIind hImax hvI).1
    have h2 := hle2 v hvI
    by_cases hc1 : (indepNbhd G I v).card = 1
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
      have hwI := (mem_indepNbhd.mp (hw.symm ▸ Finset.mem_singleton_self w)).1
      rw [hI_eq] at hwI
      rcases Finset.mem_insert.mp hwI with rfl | hwL
      · exact Or.inl (mem_s1Set.mpr ⟨hvI, hw⟩)
      · exact Or.inr (Or.inl ⟨w, hwL, mem_s1Set.mpr ⟨hvI, hw⟩⟩)
    · obtain ⟨p, q, hpq, hMeq⟩ := exists_pair_of_card_eq_two (show (indepNbhd G I v).card = 2 by omega)
      have hpI := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_self p {q})).1
      have hqI := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
      obtain ⟨j, hj, heq⟩ := hH₂_star p q ⟨hpI, hqI, hpq, v, hvI, hMeq⟩
      exact Or.inr (Or.inr ⟨j, hj, mem_s2Set.mpr ⟨hvI, hMeq.trans heq⟩⟩)
  -- Complete isolation of `S₁(b₁)` from `S₁(j)` (`j ∈ L_star \ {b₁}`).
  have hS1_not_S1j : ∀ u ∈ s1Set G I b₁, ∀ j ∈ L_star, j ≠ b₁ → ∀ v ∈ s1Set G I j, ¬G.Adj u v := by
    intro u hu j hj hjb1 v hv huv
    obtain ⟨z, hz⟩ := hB_ne b₁ hb₁
    obtain ⟨y₂, hy₂⟩ := hB_ne b₂ hb₂
    have huz := hS1_b1.2.2.1 u hu z hz
    have hzy2 : G.Adj z y₂ := (hcol b₁ hb₁ b₂ hb₂ hb12 z hz y₂ hy₂).mpr (by rw [hpure1 z hz, hpure2 y₂ hy₂])
    have huI := (mem_s1Set.mp hu).1
    have hvI := (mem_s1Set.mp hv).1
    have hzI := (mem_s2Set.mp hz).1
    have hy₂I := (mem_s2Set.mp hy₂).1
    have hjI := hLI j hj
    by_cases hjb2 : j = b₂
    · subst j
      have hnzx4 : ¬G.Adj z x₄ := fun h => hcolx4 ((hcol b₁ hb₁ b₄ hb₄ hb14 z hz x₄ hx₄).mp h |>.symm.trans (hpure1 z hz))
      exact no_P6_of_tree_le_five ht5
        (s1_adj hv).symm huv.symm huz (s2_adj_left hz) (s2_adj_left hx₄).symm
        (fun h => s1_not_adj_I hu hb₂I hb12.symm h.symm)
        (fun h => s2_not_adj_I hz hb₂I (hL_nea0 b₂ hb₂) hb12.symm h.symm)
        (hIind hb₂I ha₀I (hL_nea0 b₂ hb₂))
        (fun h => s2_not_adj_I hx₄ hb₂I (hL_nea0 b₂ hb₂) hb24 h.symm)
        (hS1_b2.2.1 v hv b₁ hb₁ hb12 z hz (hpure1 z hz))
        (s1_not_adj_I hv ha₀I (hL_nea0 b₂ hb₂).symm)
        (hS1_b2.1 v hv b₄ hb₄ hb24.symm x₄ hx₄ hcolx4)
        (s1_not_adj_I hu ha₀I (hL_nea0 b₁ hb₁).symm)
        (hS1_b1.1 u hu b₄ hb₄ hb14.symm x₄ hx₄ hcolx4) hnzx4
        (I_ne_S hb₂I huI) (I_ne_S hb₂I hzI) (hL_nea0 b₂ hb₂) (I_ne_S hb₂I hx₄I)
        (s2_ne_s1 (hL_nea0 b₁ hb₁).symm hz hv).symm (S_ne_I hvI ha₀I)
        (s2_ne_s1 (hL_nea0 b₄ hb₄).symm hx₄ hv).symm
        (S_ne_I huI ha₀I) (s2_ne_s1 (hL_nea0 b₄ hb₄).symm hx₄ hu).symm
        (s2_ne_s2_of_not_mem (s2_comm hz) hx₄ (hL_nea0 b₁ hb₁) hb14)
    · by_cases hvy2 : G.Adj v y₂
      · exact no_subdividedClaw6_of_tree_le_five ht5
          (s1_adj hv) huv.symm hvy2 (s1_adj hu) (s2_adj_right hy₂)
          (hS1_b1.2.1 u hu b₂ hb₂ hb12.symm y₂ hy₂ (hpure2 y₂ hy₂))
          (fun h => s1_not_adj_I hu hjI hjb1 h.symm)
          (fun h => s2_not_adj_I hy₂ hjI (hL_nea0 j hj) hjb2 h.symm)
          (s1_not_adj_I hv hb₁I hjb1.symm) (hIind hjI hb₁I hjb1)
          (s2_not_adj_I hy₂ hb₁I (hL_nea0 b₁ hb₁) hb12)
          (s1_not_adj_I hv hb₂I (Ne.symm hjb2)) (hIind hjI hb₂I hjb2)
          (s1_not_adj_I hu hb₂I hb12.symm) (hIind hb₁I hb₂I hb12)
          (I_ne_S hjI huI) (I_ne_S hjI hy₂I) (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hu).symm
          (S_ne_I hvI hb₁I) hjb1 (S_ne_I hy₂I hb₁I)
          (S_ne_I hvI hb₂I) hjb2 (S_ne_I huI hb₂I) hb12
      · by_cases hvz : G.Adj v z
        · exact no_subdividedClaw6_of_tree_le_five ht5
            (s2_adj_right hz) hvz.symm hzy2 (s1_adj hv) (s2_adj_right hy₂)
            hvy2
            (fun h => s1_not_adj_I hv hb₁I hjb1.symm h.symm)
            (fun h => s2_not_adj_I hy₂ hb₁I (hL_nea0 b₁ hb₁) hb12 h.symm)
            (s2_not_adj_I hz hjI (hL_nea0 j hj) hjb1) (hIind hb₁I hjI hjb1.symm)
            (s2_not_adj_I hy₂ hjI (hL_nea0 j hj) hjb2)
            (s2_not_adj_I hz hb₂I (hL_nea0 b₂ hb₂) hb12.symm) (hIind hb₁I hb₂I hb12)
            (s1_not_adj_I hv hb₂I (Ne.symm hjb2)) (hIind hjI hb₂I hjb2)
            (I_ne_S hb₁I hvI) (I_ne_S hb₁I hy₂I) (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hv).symm
            (S_ne_I hzI hjI) hjb1.symm (S_ne_I hy₂I hjI)
            (S_ne_I hzI hb₂I) hb12 (S_ne_I hvI hb₂I) hjb2
        · exact no_P6_of_tree_le_five ht5
            (s1_adj hv).symm huv.symm huz hzy2 (s2_adj_right hy₂)
            (fun h => s1_not_adj_I hu hjI hjb1 h.symm)
            (fun h => s2_not_adj_I hz hjI (hL_nea0 j hj) hjb1 h.symm)
            (fun h => s2_not_adj_I hy₂ hjI (hL_nea0 j hj) hjb2 h.symm)
            (hIind hjI hb₂I hjb2)
            hvz hvy2 (s1_not_adj_I hv hb₂I (Ne.symm hjb2))
            (hS1_b1.2.1 u hu b₂ hb₂ hb12.symm y₂ hy₂ (hpure2 y₂ hy₂))
            (s1_not_adj_I hu hb₂I hb12.symm) (s2_not_adj_I hz hb₂I (hL_nea0 b₂ hb₂) hb12.symm)
            (I_ne_S hjI huI) (I_ne_S hjI hzI) (I_ne_S hjI hy₂I) hjb2
            (s2_ne_s1 (hL_nea0 b₁ hb₁).symm hz hv).symm (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hv).symm
            (S_ne_I hvI hb₂I) (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hu).symm
            (S_ne_I huI hb₂I) (S_ne_I hzI hb₂I)
  -- Step 3: Set up `F := B b₁`, `K_b := insert b₁ (S₁ b₁)`, `F_all := F ∪ K_b`, `H_A := univ \ F_all`.
  let F : Finset α := s2Set G I a₀ b₁
  let Kb : Finset α := insert b₁ (s1Set G I b₁)
  let F_all : Finset α := F ∪ Kb
  let H_A : Finset α := Finset.univ \ F_all
  have hdisjFK : Disjoint F Kb := Finset.disjoint_left.mpr fun z hzF hzK => by
    rcases Finset.mem_insert.mp hzK with rfl | hzS
    · exact (mem_s2Set.mp hzF).1 hb₁I
    · exact s2_ne_s1 (hL_nea0 b₁ hb₁).symm hzF hzS rfl
  have hKb_isol : ∀ u ∈ Kb, ∀ w : α, G.Adj u w → w ∈ Kb ∨ w ∈ F := by
    intro u hu w huw
    rcases Finset.mem_insert.mp hu with hub1 | huS
    · subst u
      have hwI : w ∉ I := fun h => hIind hb₁I h huw.ne huw
      rcases hclass w hwI with hw0 | ⟨j, hj, hwj⟩ | ⟨j, hj, hwj⟩
      · exact (s1_not_adj_I hw0 hb₁I (hL_nea0 b₁ hb₁) huw.symm).elim
      · by_cases hjb1 : j = b₁
        · subst j; exact Or.inl (Finset.mem_insert_of_mem hwj)
        · exact (s1_not_adj_I hwj hb₁I (Ne.symm hjb1) huw.symm).elim
      · by_cases hjb1 : j = b₁
        · subst j; exact Or.inr hwj
        · exact (s2_not_adj_I hwj hb₁I (hL_nea0 b₁ hb₁) (Ne.symm hjb1) huw.symm).elim
    · by_cases hwI : w ∈ I
      · by_cases hwb1 : w = b₁
        · subst hwb1; exact Or.inl (Finset.mem_insert_self w _)
        · exact (s1_not_adj_I huS hwI hwb1 huw).elim
      · rcases hclass w hwI with hw0 | ⟨j, hj, hwj⟩ | ⟨j, hj, hwj⟩
        · exact (hS1_b1.2.2.2 u huS w hw0 huw).elim
        · by_cases hjb1 : j = b₁
          · subst hjb1; exact Or.inl (Finset.mem_insert_of_mem hwj)
          · exact (hS1_not_S1j u huS j hj hjb1 w hwj huw).elim
        · by_cases hjb1 : j = b₁
          · subst hjb1; exact Or.inr hwj
          · by_cases hcw : col w = c_maj
            · exact (hS1_b1.2.1 u huS j hj hjb1 w hwj hcw huw).elim
            · exact (hS1_b1.1 u huS j hj hjb1 w hwj hcw huw).elim
  have hF_ge3 : 3 ≤ F.card :=
    card_ge_three_of_isolated_block h3 (K := Kb) (F := F) (a₀ := a₀)
      ⟨b₁, Finset.mem_insert_self b₁ _⟩
      (fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hL_nea0 b₁ hb₁ h1.symm
        · exact (mem_s1Set.mp h2).1 ha₀I)
      (fun h => (mem_s2Set.mp h).1 ha₀I) hdisjFK.symm hKb_isol
  -- `α(F) ≤ 2` via star `{a₀, z₁, z₂, z₃, x₄}` + leaf `b₄` at `x₄`.
  have hαF : ∀ J : Finset α, J ⊆ F → G.IsIndepSet (J : Set α) → J.card ≤ 2 := by
    intro J hJsub hJind
    by_contra hgt
    have hx4_notJ : x₄ ∉ J := fun h => s2_ne_s2_of_not_mem (s2_comm (hJsub h)) hx₄ (hL_nea0 b₁ hb₁) hb14 rfl
    have hstar : (G.induce ((insert a₀ (insert x₄ J) : Finset α) : Set α)).IsTree :=
      isTree_induce_star a₀ (insert x₄ J) (fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hzJ
        · exact (s2_adj_left hx₄).symm
        · exact (s2_adj_left (hJsub hzJ)).symm) (fun z₁ hz₁ z₂ hz₂ hne hadj => by
        simp only [Finset.mem_coe, Finset.mem_insert] at hz₁ hz₂
        rcases hz₁ with hz1x | hz₁J <;> rcases hz₂ with hz2x | hz₂J
        · exact hne (hz1x.trans hz2x.symm)
        · subst z₁; exact hcolx4 ((hcol b₄ hb₄ b₁ hb₁ hb14.symm x₄ hx₄ z₂ (hJsub hz₂J)).mp hadj |>.trans (hpure1 z₂ (hJsub hz₂J)))
        · subst z₂; exact hcolx4 ((hcol b₁ hb₁ b₄ hb₄ hb14 z₁ (hJsub hz₁J) x₄ hx₄).mp hadj |>.symm.trans (hpure1 z₁ (hJsub hz₁J)))
        · exact hJind hz₁J hz₂J hne hadj)
    have hb4_not : b₄ ∉ insert a₀ (insert x₄ J) := by
      simp only [Finset.mem_insert]
      rintro (h1 | rfl | hJ)
      · exact hL_nea0 b₄ hb₄ h1
      · exact hx₄I hb₄I
      · exact (mem_s2Set.mp (hJsub hJ)).1 hb₄I
    have hT6 := isTree_induce_insert_of_unique_adj hstar hb4_not
      (Finset.mem_insert_of_mem (Finset.mem_insert_self x₄ J)) (s2_adj_right hx₄).symm (fun w hw hbw => by
      simp only [Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hwJ
      · exact (hIind hb₄I ha₀I (hL_nea0 b₄ hb₄) hbw).elim
      · rfl
      · exact (s2_not_adj_I (hJsub hwJ) hb₄I (hL_nea0 b₄ hb₄) hb14.symm hbw.symm).elim)
    have ha0_not : a₀ ∉ insert x₄ J := by
      simp only [Finset.mem_insert]
      rintro (h1 | hJ)
      · exact hx₄I (h1 ▸ ha₀I)
      · exact (mem_s2Set.mp (hJsub hJ)).1 ha₀I
    have hle := card_le_largestInducedTreeSize hT6
    rw [Finset.card_insert_of_notMem hb4_not, Finset.card_insert_of_notMem ha0_not,
      Finset.card_insert_of_notMem hx4_notJ] at hle
    omega
  -- Exact module `F` w.r.t. `H_A`.
  have hmod : ∀ v ∈ H_A, (∀ y ∈ F, G.Adj v y) ∨ (∀ y ∈ F_all, ¬G.Adj v y) := by
    intro v hvHA
    have hv_notFall := (Finset.mem_sdiff.mp hvHA).2
    have hno_Kb : ∀ y ∈ Kb, ¬G.Adj v y := fun y hy hvy => by
      rcases hKb_isol y hy v hvy.symm with hvK | hvF
      · exact hv_notFall (Finset.mem_union_right _ hvK)
      · exact hv_notFall (Finset.mem_union_left _ hvF)
    by_cases hvI : v ∈ I
    · by_cases hva0 : v = a₀
      · subst hva0; left; intro y hy; exact (s2_adj_left hy).symm
      · right; intro y hy hvy
        rcases Finset.mem_union.mp hy with hyF | hyK
        · have hvb1 : v ≠ b₁ := fun h => hv_notFall (Finset.mem_union_right _ (by subst h; exact Finset.mem_insert_self v _))
          exact s2_not_adj_I hyF hvI hva0 hvb1 hvy.symm
        · exact hno_Kb y hyK hvy
    · rcases hclass v hvI with hv0 | ⟨j, hj, hvj⟩ | ⟨j, hj, hvj⟩
      · -- `v ∈ S₁(a₀)`: cannot split `z₁, z₂ ∈ F`!
        by_cases hhit : ∃ z₁ ∈ F, G.Adj v z₁
        · left
          obtain ⟨z₁, hz₁, hvz₁⟩ := hhit
          intro z₂ hz₂
          by_contra hnvz₂
          obtain ⟨y₂, hy₂⟩ := hB_ne b₂ hb₂
          have hz₁I := (mem_s2Set.mp hz₁).1
          have hz₂I := (mem_s2Set.mp hz₂).1
          have hy₂I := (mem_s2Set.mp hy₂).1
          have hz2_nx4 : ¬G.Adj z₂ x₄ := fun h => hcolx4 ((hcol b₁ hb₁ b₄ hb₄ hb14 z₂ hz₂ x₄ hx₄).mp h |>.symm.trans (hpure1 z₂ hz₂))
          have hz1_nx4 : ¬G.Adj z₁ x₄ := fun h => hcolx4 ((hcol b₁ hb₁ b₄ hb₄ hb14 z₁ hz₁ x₄ hx₄).mp h |>.symm.trans (hpure1 z₁ hz₁))
          have hy2_nx4 : ¬G.Adj y₂ x₄ := fun h => hcolx4 ((hcol b₂ hb₂ b₄ hb₄ hb24 y₂ hy₂ x₄ hx₄).mp h |>.symm.trans (hpure2 y₂ hy₂))
          have hz1_y2 : G.Adj z₁ y₂ := (hcol b₁ hb₁ b₂ hb₂ hb12 z₁ hz₁ y₂ hy₂).mpr (by rw [hpure1 z₁ hz₁, hpure2 y₂ hy₂])
          have hz2_y2 : G.Adj z₂ y₂ := (hcol b₁ hb₁ b₂ hb₂ hb12 z₂ hz₂ y₂ hy₂).mpr (by rw [hpure1 z₂ hz₂, hpure2 y₂ hy₂])
          by_cases hvx4 : G.Adj v x₄
          · by_cases hvy2 : G.Adj v y₂
            · exact no_subdividedClaw6_of_tree_le_five ht5
                (s2_adj_right hy₂) hvy2.symm hz2_y2.symm hvx4 (s2_adj_right hz₂)
                hnvz₂
                (fun h => s1_not_adj_I hv0 hb₂I (hL_nea0 b₂ hb₂) h.symm)
                (fun h => s2_not_adj_I hz₂ hb₂I (hL_nea0 b₂ hb₂) hb12.symm h.symm)
                hy2_nx4 (fun h => s2_not_adj_I hx₄ hb₂I (hL_nea0 b₂ hb₂) hb24 h.symm)
                hz2_nx4
                (s2_not_adj_I hy₂ hb₁I (hL_nea0 b₁ hb₁) hb12) (hIind hb₂I hb₁I hb12.symm)
                (s1_not_adj_I hv0 hb₁I (hL_nea0 b₁ hb₁))
                (s2_not_adj_I hx₄ hb₁I (hL_nea0 b₁ hb₁) hb14)
                (I_ne_S hb₂I hvI) (I_ne_S hb₂I hz₂I) (s2_ne_s1 (hL_nea0 b₁ hb₁).symm hz₂ hv0).symm
                (s2_ne_s2_of_not_mem (s2_comm hy₂) hx₄ (hL_nea0 b₂ hb₂) hb24) (I_ne_S hb₂I hx₄I)
                (s2_ne_s2_of_not_mem (s2_comm hz₂) hx₄ (hL_nea0 b₁ hb₁) hb14)
                (S_ne_I hy₂I hb₁I) hb12.symm (S_ne_I hvI hb₁I) (S_ne_I hx₄I hb₁I)
            · exact no_subdividedClaw6_of_tree_le_five ht5
                (s2_adj_right hz₁) hvz₁.symm hz1_y2 hvx4 (s2_adj_right hy₂)
                hvy2
                (fun h => s1_not_adj_I hv0 hb₁I (hL_nea0 b₁ hb₁) h.symm)
                (fun h => s2_not_adj_I hy₂ hb₁I (hL_nea0 b₁ hb₁) hb12 h.symm)
                hz1_nx4 (fun h => s2_not_adj_I hx₄ hb₁I (hL_nea0 b₁ hb₁) hb14 h.symm)
                hy2_nx4
                (s2_not_adj_I hz₁ hb₂I (hL_nea0 b₂ hb₂) hb12.symm) (hIind hb₁I hb₂I hb12)
                (s1_not_adj_I hv0 hb₂I (hL_nea0 b₂ hb₂))
                (s2_not_adj_I hx₄ hb₂I (hL_nea0 b₂ hb₂) hb24)
                (I_ne_S hb₁I hvI) (I_ne_S hb₁I hy₂I) (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hv0).symm
                (s2_ne_s2_of_not_mem (s2_comm hz₁) hx₄ (hL_nea0 b₁ hb₁) hb14) (I_ne_S hb₁I hx₄I)
                (s2_ne_s2_of_not_mem (s2_comm hy₂) hx₄ (hL_nea0 b₂ hb₂) hb24)
                (S_ne_I hz₁I hb₂I) hb12 (S_ne_I hvI hb₂I) (S_ne_I hx₄I hb₂I)
          · exact no_subdividedClaw6_of_tree_le_five ht5
              (s1_adj hv0).symm (s2_adj_left hz₂).symm (s2_adj_left hx₄).symm
              (s2_adj_right hz₂) (s2_adj_right hx₄)
              hz2_nx4 hnvz₂ hvx4
              (hIind ha₀I hb₁I (hL_nea0 b₁ hb₁).symm) (s1_not_adj_I hv0 hb₁I (hL_nea0 b₁ hb₁))
              (s2_not_adj_I hx₄ hb₁I (hL_nea0 b₁ hb₁) hb14)
              (hIind ha₀I hb₄I (hL_nea0 b₄ hb₄).symm) (s1_not_adj_I hv0 hb₄I (hL_nea0 b₄ hb₄))
              (s2_not_adj_I hz₂ hb₄I (hL_nea0 b₄ hb₄) hb14.symm) (hIind hb₁I hb₄I hb14)
              (s2_ne_s1 (hL_nea0 b₁ hb₁).symm hz₂ hv0).symm (s2_ne_s1 (hL_nea0 b₄ hb₄).symm hx₄ hv0).symm
              (s2_ne_s2_of_not_mem (s2_comm hz₂) hx₄ (hL_nea0 b₁ hb₁) hb14)
              (hL_nea0 b₁ hb₁).symm (S_ne_I hvI hb₁I) (S_ne_I hx₄I hb₁I)
              (hL_nea0 b₄ hb₄).symm (S_ne_I hvI hb₄I) (S_ne_I hz₂I hb₄I) hb14
        · right; push Not at hhit
          intro y hy hvy
          rcases Finset.mem_union.mp hy with hyF | hyK
          · exact hhit y hyF hvy
          · exact hno_Kb y hyK hvy
      · -- `v ∈ S₁(j)` (`j ∈ L_star`, `j ≠ b₁`)
        have hjb1 : j ≠ b₁ := fun h => hv_notFall (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvj)))
        by_cases hjb2 : j = b₂
        · subst hjb2
          right; intro y hy hvy
          rcases Finset.mem_union.mp hy with hyF | hyK
          · exact hS1_b2.2.1 v hvj b₁ hb₁ hb12 y hyF (hpure1 y hyF) hvy
          · exact hno_Kb y hyK hvy
        · by_cases hhit : ∃ z₁ ∈ F, G.Adj v z₁
          · left
            obtain ⟨z₁, hz₁, hvz₁⟩ := hhit
            intro z₂ hz₂
            by_contra hnvz₂
            obtain ⟨y₂, hy₂⟩ := hB_ne b₂ hb₂
            have hz₁I := (mem_s2Set.mp hz₁).1
            have hz₂I := (mem_s2Set.mp hz₂).1
            have hy₂I := (mem_s2Set.mp hy₂).1
            have hjI := hLI j hj
            have hz1_y2 : G.Adj z₁ y₂ := (hcol b₁ hb₁ b₂ hb₂ hb12 z₁ hz₁ y₂ hy₂).mpr (by rw [hpure1 z₁ hz₁, hpure2 y₂ hy₂])
            have hz2_y2 : G.Adj z₂ y₂ := (hcol b₁ hb₁ b₂ hb₂ hb12 z₂ hz₂ y₂ hy₂).mpr (by rw [hpure1 z₂ hz₂, hpure2 y₂ hy₂])
            by_cases hvy2 : G.Adj v y₂
            · exact no_subdividedClaw6_of_tree_le_five ht5
                (s2_adj_right hy₂) hvy2.symm hz2_y2.symm (s1_adj hvj) (s2_adj_right hz₂)
                hnvz₂
                (fun h => s1_not_adj_I hvj hb₂I (Ne.symm hjb2) h.symm)
                (fun h => s2_not_adj_I hz₂ hb₂I (hL_nea0 b₂ hb₂) hb12.symm h.symm)
                (s2_not_adj_I hy₂ hjI (hL_nea0 j hj) hjb2) (hIind hb₂I hjI (Ne.symm hjb2))
                (s2_not_adj_I hz₂ hjI (hL_nea0 j hj) hjb1)
                (s2_not_adj_I hy₂ hb₁I (hL_nea0 b₁ hb₁) hb12) (hIind hb₂I hb₁I hb12.symm)
                (s1_not_adj_I hvj hb₁I hjb1.symm) (hIind hjI hb₁I hjb1)
                (I_ne_S hb₂I hvI) (I_ne_S hb₂I hz₂I) (s2_ne_s1 (hL_nea0 b₁ hb₁).symm hz₂ hvj).symm
                (S_ne_I hy₂I hjI) (Ne.symm hjb2) (S_ne_I hz₂I hjI)
                (S_ne_I hy₂I hb₁I) hb12.symm (S_ne_I hvI hb₁I) hjb1
            · exact no_subdividedClaw6_of_tree_le_five ht5
                (s2_adj_right hz₁) hvz₁.symm hz1_y2 (s1_adj hvj) (s2_adj_right hy₂)
                hvy2
                (fun h => s1_not_adj_I hvj hb₁I hjb1.symm h.symm)
                (fun h => s2_not_adj_I hy₂ hb₁I (hL_nea0 b₁ hb₁) hb12 h.symm)
                (s2_not_adj_I hz₁ hjI (hL_nea0 j hj) hjb1) (hIind hb₁I hjI hjb1.symm)
                (s2_not_adj_I hy₂ hjI (hL_nea0 j hj) hjb2)
                (s2_not_adj_I hz₁ hb₂I (hL_nea0 b₂ hb₂) hb12.symm) (hIind hb₁I hb₂I hb12)
                (s1_not_adj_I hvj hb₂I (Ne.symm hjb2)) (hIind hjI hb₂I hjb2)
                (I_ne_S hb₁I hvI) (I_ne_S hb₁I hy₂I) (s2_ne_s1 (hL_nea0 b₂ hb₂).symm hy₂ hvj).symm
                (S_ne_I hz₁I hjI) hjb1.symm (S_ne_I hy₂I hjI)
                (S_ne_I hz₁I hb₂I) hb12 (S_ne_I hvI hb₂I) hjb2
          · right; push Not at hhit
            intro y hy hvy
            rcases Finset.mem_union.mp hy with hyF | hyK
            · exact hhit y hyF hvy
            · exact hno_Kb y hyK hvy
      · -- `v ∈ B j` (`j ≠ b₁`): pure `c_maj` sees all of `F`, else misses all of `F_all`!
        have hjb1 : j ≠ b₁ := fun h => hv_notFall (Finset.mem_union_left _ (by subst h; exact hvj))
        by_cases hcv : col v = c_maj
        · left; intro y hy
          exact (hcol j hj b₁ hb₁ hjb1 v hvj y hy).mpr (by rw [hcv, hpure1 y hy])
        · right; intro y hy hvy
          rcases Finset.mem_union.mp hy with hyF | hyK
          · exact hcv ((hcol j hj b₁ hb₁ hjb1 v hvj y hyF).mp hvy |>.trans (hpure1 y hyF))
          · exact hno_Kb y hyK hvy
  -- Step 4: Connectivity & sizes of `H_A`, `F_all`, then `block_one_and_two_pathCover` + `k3_module_fan_reduction`!
  have ha₀HA : a₀ ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
    rcases Finset.mem_union.mp h with hF | hK
    · exact (mem_s2Set.mp hF).1 ha₀I
    · rcases Finset.mem_insert.mp hK with h1 | h2
      · exact hL_nea0 b₁ hb₁ h1.symm
      · exact (mem_s1Set.mp h2).1 ha₀I⟩
  have hb₂HA : b₂ ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
    rcases Finset.mem_union.mp h with hF | hK
    · exact (mem_s2Set.mp hF).1 hb₂I
    · rcases Finset.mem_insert.mp hK with h1 | h2
      · exact hb12 h1.symm
      · exact (mem_s1Set.mp h2).1 hb₂I⟩
  have hHA2 : 2 ≤ H_A.card := by
    have hsub : ({a₀, b₂} : Finset α) ⊆ H_A := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact (by rw [Finset.card_pair (hL_nea0 b₂ hb₂).symm] : 2 ≤ ({a₀, b₂} : Finset α).card).trans
      (Finset.card_le_card hsub)
  have hFall3 : 3 ≤ F_all.card := hF_ge3.trans (Finset.card_le_card Finset.subset_union_left)
  have hHA_conn : (G.induce (H_A : Set α)).Connected := by
    have : Nonempty ↥(H_A : Set α) := ⟨⟨a₀, ha₀HA⟩⟩
    have hreach_j : ∀ j ∈ L_star, j ≠ b₁ → (hjHA : j ∈ H_A) →
        (G.induce (H_A : Set α)).Reachable ⟨j, hjHA⟩ ⟨a₀, ha₀HA⟩ := by
      intro j hj hjb1 hjHA
      obtain ⟨y, hy⟩ := hB_ne j hj
      have hyHA : y ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        rcases Finset.mem_union.mp h with hF | hK
        · exact s2_ne_s2_of_not_mem (s2_comm hy) hF (hL_nea0 j hj) hjb1 rfl
        · rcases Finset.mem_insert.mp hK with h1 | h2
          · exact (mem_s2Set.mp hy).1 (h1.symm ▸ hb₁I)
          · exact s2_ne_s1 (hL_nea0 j hj).symm hy h2 rfl⟩
      exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨j, hjHA⟩ ⟨y, hyHA⟩ from
          (s2_adj_right hy).symm)).trans
        (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨y, hyHA⟩ ⟨a₀, ha₀HA⟩ from
          s2_adj_left (G := G) hy))
    have hreach : ∀ z : ↥(H_A : Set α), (G.induce (H_A : Set α)).Reachable z ⟨a₀, ha₀HA⟩ := by
      rintro ⟨z, hzHA⟩
      have hz_notFall := (Finset.mem_sdiff.mp hzHA).2
      by_cases hzI : z ∈ I
      · rw [hI_eq] at hzI
        rcases Finset.mem_insert.mp hzI with rfl | hzL
        · exact SimpleGraph.Reachable.refl _
        · have hzb1 : z ≠ b₁ := fun h => hz_notFall (Finset.mem_union_right _ (by subst h; exact Finset.mem_insert_self z _))
          exact hreach_j z hzL hzb1 hzHA
      · rcases hclass z hzI with hz0 | ⟨j, hj, hzj⟩ | ⟨j, hj, hzj⟩
        · exact SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨a₀, ha₀HA⟩ from s1_adj (G := G) hz0)
        · have hjb1 : j ≠ b₁ := fun h => hz_notFall (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hzj)))
          have hjHA : j ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            rcases Finset.mem_union.mp h with hF | hK
            · exact (mem_s2Set.mp hF).1 (hLI j hj)
            · rcases Finset.mem_insert.mp hK with h1 | h2
              · exact hjb1 h1
              · exact (mem_s1Set.mp h2).1 (hLI j hj)⟩
          exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨j, hjHA⟩ from
            s1_adj (G := G) hzj)).trans (hreach_j j hj hjb1 hjHA)
        · exact SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨z, hzHA⟩ ⟨a₀, ha₀HA⟩ from
            s2_adj_left (G := G) hzj)
    exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
  have hjoin : ∀ u ∈ Kb, ∀ y ∈ F, G.Adj u y := fun u hu y hy => by
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact (s2_adj_right hy).symm
    · exact hS1_b1.2.2.1 u huS y hy
  obtain ⟨⟨y₁, hy₁F, y₂, hy₂F, hy12⟩, ⟨P_F, hPFne, hPFnd, hPFch, hPFcov, hPFh, hPFl⟩,
      ⟨P_F1, P_F2, hPF1ne, hPF2ne, hPF12nd, hPF1ch, hPF2ch, hPF12cov, hPF1h, hPF1l, hPF2h, hPF2l⟩⟩ :=
    block_one_and_two_pathCover G hdisjFK ⟨b₁, Finset.mem_insert_self b₁ _⟩ hF_ge3 hαF
      (s1Set_insert_clique hIind hImax hb₁I) hjoin
  have ⟨hPF1nd, hPF2nd, hdisj12⟩ := List.nodup_append.mp hPF12nd
  have hred := k3_module_fan_reduction G h3 H_A F_all F Finset.sdiff_disjoint
    (Finset.sdiff_union_of_subset (Finset.subset_univ _)) Finset.subset_union_left hHA2 hFall3 hHA_conn hmod
    hy₁F hy₂F hy12 P_F hPFne hPFnd hPFch hPFcov hPFh hPFl
    P_F1 P_F2 hPF1ne hPF2ne hPF1nd hPF2nd (fun x hx1 hx2 => hdisj12 x hx1 x hx2 rfl)
    hPF1ch hPF2ch (fun x => by simpa only [List.mem_append] using hPF12cov x) hPF1h hPF1l hPF2h hPF2l
  have hVcard_lt : (H_A ∪ {y₁, y₂}).card < Fintype.card α := by
    have hlt := hred.2.2.1
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at hlt
    exact hlt
  exact hred.2.2.2 (hmin (H_A ∪ {y₁, y₂}) hVcard_lt hred.2.1)

/-! ### Section 7: Subcase M2-IIc — 1-Cluster Star (`Full Star` and `r-Star + {c}`) -/

open Classical in
/-- Global `S₁` properties in a 1-Cluster Star (`B = ⋃_{b ∈ L} S₂(a₀, b)` complete `r`-partite,
`3 ≤ r`): `α(B i) ≤ 3`, every `u ∈ H_glob i` sees all other `B j`, and `A i = B i ∪ H_glob i` is
complete `r`-partite across distinct `i ≠ j ∈ L_star`. -/
private lemma m2_oneCluster_global_props {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {a₀ : α} {L_star : Finset α}
    (hLsub : L_star ⊆ I.erase a₀) (hL3 : 3 ≤ L_star.card)
    (hB_ne : ∀ b ∈ L_star, (s2Set G I a₀ b).Nonempty)
    (hcrossB : ∀ i ∈ L_star, ∀ j ∈ L_star, i ≠ j →
      ∀ x ∈ s2Set G I a₀ i, ∀ y ∈ s2Set G I a₀ j, G.Adj x y) :
    let Hglob (i : α) : Finset α :=
      (s1Set G I i).filter (fun u => ∃ j ∈ L_star, j ≠ i ∧ ∃ y ∈ s2Set G I a₀ j, G.Adj u y)
    let A (i : α) : Finset α := s2Set G I a₀ i ∪ Hglob i
    (∀ i ∈ L_star, ∀ J : Finset α, J ⊆ s2Set G I a₀ i → G.IsIndepSet (J : Set α) → J.card ≤ 3) ∧
    (∀ i ∈ L_star, ∀ u ∈ Hglob i, ∀ j ∈ L_star, j ≠ i → ∀ y ∈ s2Set G I a₀ j, G.Adj u y) ∧
    (∀ i ∈ L_star, ∀ j ∈ L_star, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v) := by
  classical
  intro Hglob A
  have hLI : ∀ b ∈ L_star, b ∈ I := fun b hb => Finset.mem_of_mem_erase (hLsub hb)
  have hL_nea0 : ∀ b ∈ L_star, b ≠ a₀ := fun b hb => Finset.ne_of_mem_erase (hLsub hb)
  -- 1. `α(B i) ≤ 3` via `K_{1,5}` centered at `y ∈ B j` (`j ≠ i`) with leaves `insert j J`.
  have hα : ∀ i ∈ L_star, ∀ J : Finset α, J ⊆ s2Set G I a₀ i → G.IsIndepSet (J : Set α) → J.card ≤ 3 := by
    intro i hi J hJsub hJind
    by_contra hgt
    have her_pos : 0 < (L_star.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨j, hj_er⟩ := Finset.card_pos.mp her_pos
    have hj := Finset.mem_of_mem_erase hj_er
    have hji := Finset.ne_of_mem_erase hj_er
    obtain ⟨y, hy⟩ := hB_ne j hj
    have hj_notJ : j ∉ J := fun h => (mem_s2Set.mp (hJsub h)).1 (hLI j hj)
    have hstar := card_add_one_le_largestInducedTreeSize_of_star y (insert j J)
      (fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hzJ
        · exact s2_adj_right hy
        · exact hcrossB j hj i hi hji y hy z (hJsub hzJ))
      (fun z₁ hz₁ z₂ hz₂ hne hadj => by
        simp only [Finset.mem_coe, Finset.mem_insert] at hz₁ hz₂
        rcases hz₁ with hz1j | hz₁J <;> rcases hz₂ with hz2j | hz₂J
        · exact hne (hz1j.trans hz2j.symm)
        · subst z₁; exact s2_not_adj_I (hJsub hz₂J) (hLI j hj) (hL_nea0 j hj) hji hadj.symm
        · subst z₂; exact s2_not_adj_I (hJsub hz₁J) (hLI j hj) (hL_nea0 j hj) hji hadj
        · exact hJind hz₁J hz₂J hne hadj)
    rw [Finset.card_insert_of_notMem hj_notJ] at hstar
    omega
  -- 2. Every `u ∈ Hglob i` sees ALL of `B j` (`j ∈ L_star \ {i}`).
  have hstep : ∀ {i j₁ j₂ u y₁ y₂ : α}, i ∈ L_star → j₁ ∈ L_star → j₂ ∈ L_star →
      j₁ ≠ i → j₂ ≠ i → j₁ ≠ j₂ →
      u ∈ s1Set G I i → y₁ ∈ s2Set G I a₀ j₁ → y₂ ∈ s2Set G I a₀ j₂ →
      G.Adj u y₁ → G.Adj u y₂ := by
    intro i j₁ j₂ u y₁ y₂ hi hj₁ hj₂ hj1i hj2i hj12 hu hy₁ hy₂ huy₁
    by_contra hnuy₂
    have hy12 : G.Adj y₁ y₂ := hcrossB j₁ hj₁ j₂ hj₂ hj12 y₁ hy₁ y₂ hy₂
    have huI := (mem_s1Set.mp hu).1
    have hy₁I := (mem_s2Set.mp hy₁).1
    have hy₂I := (mem_s2Set.mp hy₂).1
    have hiI := hLI i hi
    have hj₁I := hLI j₁ hj₁
    have hj₂I := hLI j₂ hj₂
    exact no_subdividedClaw6_of_tree_le_five ht5
      (s2_adj_right hy₁) huy₁.symm hy12 (s1_adj hu) (s2_adj_right hy₂)
      hnuy₂
      (fun h => s1_not_adj_I hu hj₁I hj1i h.symm)
      (fun h => s2_not_adj_I hy₂ hj₁I (hL_nea0 j₁ hj₁) hj12 h.symm)
      (s2_not_adj_I hy₁ hiI (hL_nea0 i hi) hj1i.symm) (hIind hj₁I hiI hj1i)
      (s2_not_adj_I hy₂ hiI (hL_nea0 i hi) hj2i.symm)
      (s2_not_adj_I hy₁ hj₂I (hL_nea0 j₂ hj₂) hj12.symm) (hIind hj₁I hj₂I hj12)
      (s1_not_adj_I hu hj₂I hj2i) (hIind hiI hj₂I hj2i.symm)
      (I_ne_S hj₁I huI) (I_ne_S hj₁I hy₂I) (s2_ne_s1 (hL_nea0 j₂ hj₂).symm hy₂ hu).symm
      (S_ne_I hy₁I hiI) hj1i (S_ne_I hy₂I hiI)
      (S_ne_I hy₁I hj₂I) hj12 (S_ne_I huI hj₂I) hj2i.symm
  have hglob_B : ∀ i ∈ L_star, ∀ u ∈ Hglob i, ∀ j ∈ L_star, j ≠ i → ∀ y ∈ s2Set G I a₀ j, G.Adj u y := by
    intro i hi u hu j hj hji y hy
    have huS := (Finset.mem_filter.mp hu).1
    obtain ⟨j₁, hj₁, hj1i, y₁, hy₁, huy₁⟩ := (Finset.mem_filter.mp hu).2
    by_cases hj1j : j₁ = j
    · subst hj1j
      have her2 : 0 < ((L_star.erase i).erase j₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj1i, hj₁⟩), Finset.card_erase_of_mem hi]
        omega
      obtain ⟨j₃, hj₃_er⟩ := Finset.card_pos.mp her2
      have hj31 := Finset.ne_of_mem_erase hj₃_er
      have hj3i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj₃_er)
      have hj₃ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj₃_er)
      obtain ⟨y₃, hy₃⟩ := hB_ne j₃ hj₃
      have huy₃ := hstep hi hj₁ hj₃ hj1i hj3i hj31.symm huS hy₁ hy₃ huy₁
      exact hstep hi hj₃ hj₁ hj3i hj1i hj31 huS hy₃ hy huy₃
    · exact hstep hi hj₁ hj hj1i hji hj1j huS hy₁ hy huy₁
  -- 3. `Hglob i` and `Hglob j` (`i ≠ j`) are completely joined, hence `A i` is complete `r`-partite.
  have hglob_glob : ∀ i ∈ L_star, ∀ j ∈ L_star, i ≠ j → ∀ u ∈ Hglob i, ∀ v ∈ Hglob j, G.Adj u v := by
    intro i hi j hj hij u hu v hv
    by_contra hnuv
    have her2 : 0 < ((L_star.erase i).erase j).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩), Finset.card_erase_of_mem hi]
      omega
    obtain ⟨k, hk_er⟩ := Finset.card_pos.mp her2
    have hkj := Finset.ne_of_mem_erase hk_er
    have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk_er)
    have hk := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk_er)
    obtain ⟨y₃, hy₃⟩ := hB_ne k hk
    have huS := (Finset.mem_filter.mp hu).1
    have hvS := (Finset.mem_filter.mp hv).1
    have huy₃ := hglob_B i hi u hu k hk hki y₃ hy₃
    have hvy₃ := hglob_B j hj v hv k hk hkj y₃ hy₃
    have huI := (mem_s1Set.mp huS).1
    have hvI := (mem_s1Set.mp hvS).1
    have hy₃I := (mem_s2Set.mp hy₃).1
    have hiI := hLI i hi
    have hjI := hLI j hj
    have hkI := hLI k hk
    exact no_subdividedClaw6_of_tree_le_five ht5
      (s2_adj_right hy₃) huy₃.symm hvy₃.symm (s1_adj huS) (s1_adj hvS)
      hnuv
      (fun h => s1_not_adj_I huS hkI hki h.symm)
      (fun h => s1_not_adj_I hvS hkI hkj h.symm)
      (s2_not_adj_I hy₃ hiI (hL_nea0 i hi) hki.symm) (hIind hkI hiI hki)
      (s1_not_adj_I hvS hiI hij)
      (s2_not_adj_I hy₃ hjI (hL_nea0 j hj) hkj.symm) (hIind hkI hjI hkj)
      (s1_not_adj_I huS hjI hij.symm) (hIind hiI hjI hij)
      (I_ne_S hkI huI) (I_ne_S hkI hvI) (s1_ne_s1 huS hvS hij)
      (S_ne_I hy₃I hiI) hki (S_ne_I hvI hiI)
      (S_ne_I hy₃I hjI) hkj (S_ne_I huI hjI) hij
  have hcrossA : ∀ i ∈ L_star, ∀ j ∈ L_star, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v := by
    intro i hi j hj hij u hu v hv
    rcases Finset.mem_union.mp hu with huB | huG <;> rcases Finset.mem_union.mp hv with hvB | hvG
    · exact hcrossB i hi j hj hij u huB v hvB
    · exact (hglob_B j hj v hvG i hi hij u huB).symm
    · exact hglob_B i hi u huG j hj hij.symm v hvB
    · exact hglob_glob i hi j hj hij u huG v hvG
  exact ⟨hα, hglob_B, hcrossA⟩

/-- Local `S₁` isolation and unique `S₁(a₀)`-linked local star-leaf theorem in a 1-Cluster Star. -/
private lemma m2_oneCluster_local_props {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    {a₀ : α} (ha₀I : a₀ ∈ I) {L_star : Finset α}
    (hLsub : L_star ⊆ I.erase a₀) (hL3 : 3 ≤ L_star.card)
    (hB_ne : ∀ b ∈ L_star, (s2Set G I a₀ b).Nonempty)
    (hcrossB : ∀ i ∈ L_star, ∀ j ∈ L_star, i ≠ j →
      ∀ x ∈ s2Set G I a₀ i, ∀ y ∈ s2Set G I a₀ j, G.Adj x y) :
    let isLoc (i u : α) : Prop :=
      u ∈ s1Set G I i ∧ ∀ j ∈ L_star, j ≠ i → ∀ y ∈ s2Set G I a₀ j, ¬G.Adj u y
    (∀ i ∈ L_star, ∀ u, isLoc i u → ∀ j ∈ L_star, j ≠ i → ∀ v ∈ s1Set G I j, ¬G.Adj u v) ∧
    (∀ c ∈ (I.erase a₀) \ L_star, ∀ uc ∈ s1Set G I c, ∀ i ∈ L_star, ∀ u, isLoc i u → ¬G.Adj u uc) ∧
    (∀ i ∈ L_star, ∀ u, isLoc i u → ∀ v ∈ s1Set G I a₀, G.Adj u v →
      ∀ j ∈ L_star, j ≠ i → ∀ y ∈ s2Set G I a₀ j, G.Adj v y) ∧
    (∀ i₁ ∈ L_star, ∀ i₂ ∈ L_star, i₁ ≠ i₂ →
      (∃ u₁, isLoc i₁ u₁ ∧ ∃ v₁ ∈ s1Set G I a₀, G.Adj u₁ v₁) →
      ¬(∃ u₂, isLoc i₂ u₂ ∧ ∃ v₂ ∈ s1Set G I a₀, G.Adj u₂ v₂)) ∧
    (∀ c ∈ (I.erase a₀) \ L_star,
      (∀ uc ∈ s1Set G I c, ∀ j ∈ L_star, ∀ y ∈ s2Set G I a₀ j, ¬G.Adj uc y) →
      (∃ uc ∈ s1Set G I c, ∃ u₀ ∈ s1Set G I a₀, G.Adj uc u₀) →
      ∀ i ∈ L_star, ¬(∃ u, isLoc i u ∧ ∃ v ∈ s1Set G I a₀, G.Adj u v)) := by
  classical
  intro isLoc
  have hLI : ∀ b ∈ L_star, b ∈ I := fun b hb => Finset.mem_of_mem_erase (hLsub hb)
  have hL_nea0 : ∀ b ∈ L_star, b ≠ a₀ := fun b hb => Finset.ne_of_mem_erase (hLsub hb)
  have hGP := m2_oneCluster_global_props ht5 hIind hLsub hL3 hB_ne hcrossB
  -- 1. Local `u ∈ S₁(i)` misses every `v ∈ S₁(j)` (`j ∈ L_star \ {i}`).
  have h1 : ∀ i ∈ L_star, ∀ u, isLoc i u → ∀ j ∈ L_star, j ≠ i → ∀ v ∈ s1Set G I j, ¬G.Adj u v := by
    intro i hi u ⟨huS, huLoc⟩ j hj hji v hvS huv
    have her2 : 0 < ((L_star.erase i).erase j).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, hj⟩), Finset.card_erase_of_mem hi]
      omega
    obtain ⟨k, hk_er⟩ := Finset.card_pos.mp her2
    have hkj := Finset.ne_of_mem_erase hk_er
    have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk_er)
    have hk := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk_er)
    obtain ⟨y₃, hy₃⟩ := hB_ne k hk
    have huI := (mem_s1Set.mp huS).1
    have hvI := (mem_s1Set.mp hvS).1
    have hy₃I := (mem_s2Set.mp hy₃).1
    have hiI := hLI i hi
    have hjI := hLI j hj
    have hkI := hLI k hk
    by_cases hvG : ∃ j' ∈ L_star, j' ≠ j ∧ ∃ y' ∈ s2Set G I a₀ j', G.Adj v y'
    · have hvy₃ : G.Adj v y₃ := hGP.2.1 j hj v (Finset.mem_filter.mpr ⟨hvS, hvG⟩) k hk hkj y₃ hy₃
      exact no_subdividedClaw6_of_tree_le_five ht5
        (s1_adj hvS) huv.symm hvy₃ (s1_adj huS) (s2_adj_right hy₃)
        (huLoc k hk hki y₃ hy₃)
        (fun h => s1_not_adj_I huS hjI hji h.symm)
        (fun h => s2_not_adj_I hy₃ hjI (hL_nea0 j hj) hkj.symm h.symm)
        (s1_not_adj_I hvS hiI hji.symm) (hIind hjI hiI hji)
        (s2_not_adj_I hy₃ hiI (hL_nea0 i hi) hki.symm)
        (s1_not_adj_I hvS hkI hkj) (hIind hjI hkI hkj.symm)
        (s1_not_adj_I huS hkI hki) (hIind hiI hkI hki.symm)
        (I_ne_S hjI huI) (I_ne_S hjI hy₃I) (s2_ne_s1 (hL_nea0 k hk).symm hy₃ huS).symm
        (S_ne_I hvI hiI) hji (S_ne_I hy₃I hiI)
        (S_ne_I hvI hkI) hkj.symm (S_ne_I huI hkI) hki.symm
    · push Not at hvG
      obtain ⟨w, hw⟩ := hB_ne j hj
      have hwy₃ : G.Adj w y₃ := hcrossB j hj k hk hkj.symm w hw y₃ hy₃
      have hwI := (mem_s2Set.mp hw).1
      by_cases hvw : G.Adj v w
      · exact no_P6_of_tree_le_five ht5
          (s1_adj huS).symm huv hvw hwy₃ (s2_adj_right hy₃)
          (fun h => s1_not_adj_I hvS hiI hji.symm h.symm)
          (fun h => s2_not_adj_I hw hiI (hL_nea0 i hi) hji.symm h.symm)
          (fun h => s2_not_adj_I hy₃ hiI (hL_nea0 i hi) hki.symm h.symm)
          (hIind hiI hkI hki.symm)
          (huLoc j hj hji w hw) (huLoc k hk hki y₃ hy₃) (s1_not_adj_I huS hkI hki)
          (hvG k hk hkj y₃ hy₃) (s1_not_adj_I hvS hkI hkj)
          (s2_not_adj_I hw hkI (hL_nea0 k hk) hkj)
          (I_ne_S hiI hvI) (I_ne_S hiI hwI) (I_ne_S hiI hy₃I) hki.symm
          (s2_ne_s1 (hL_nea0 j hj).symm hw huS).symm (s2_ne_s1 (hL_nea0 k hk).symm hy₃ huS).symm
          (S_ne_I huI hkI) (s2_ne_s1 (hL_nea0 k hk).symm hy₃ hvS).symm (S_ne_I hvI hkI) (S_ne_I hwI hkI)
      · exact no_P6_of_tree_le_five ht5
          (s1_adj huS).symm huv (s1_adj hvS) (s2_adj_right hw).symm hwy₃
          (fun h => s1_not_adj_I hvS hiI hji.symm h.symm)
          (hIind hiI hjI hji.symm)
          (fun h => s2_not_adj_I hw hiI (hL_nea0 i hi) hji.symm h.symm)
          (fun h => s2_not_adj_I hy₃ hiI (hL_nea0 i hi) hki.symm h.symm)
          (s1_not_adj_I huS hjI hji) (huLoc j hj hji w hw) (huLoc k hk hki y₃ hy₃)
          hvw (hvG k hk hkj y₃ hy₃)
          (fun h => s2_not_adj_I hy₃ hjI (hL_nea0 j hj) hkj.symm h.symm)
          (I_ne_S hiI hvI) hji.symm (I_ne_S hiI hwI) (I_ne_S hiI hy₃I)
          (S_ne_I huI hjI) (s2_ne_s1 (hL_nea0 j hj).symm hw huS).symm
          (s2_ne_s1 (hL_nea0 k hk).symm hy₃ huS).symm
          (s2_ne_s1 (hL_nea0 j hj).symm hw hvS).symm (s2_ne_s1 (hL_nea0 k hk).symm hy₃ hvS).symm
          (I_ne_S hjI hy₃I)
  -- 2. Local `u ∈ S₁(i)` misses every `uc ∈ S₁(c)` (`c ∈ I_out`).
  have h2 : ∀ c ∈ (I.erase a₀) \ L_star, ∀ uc ∈ s1Set G I c, ∀ i ∈ L_star, ∀ u, isLoc i u → ¬G.Adj u uc := by
    intro c hcOut uc huc i hi u ⟨huS, huLoc⟩ huuc
    have hcI := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hcOut).1
    have hca0 := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hcOut).1
    have hcnotL := (Finset.mem_sdiff.mp hcOut).2
    have her_pos : 0 < (L_star.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨j, hj_er⟩ := Finset.card_pos.mp her_pos
    have hj := Finset.mem_of_mem_erase hj_er
    have hji := Finset.ne_of_mem_erase hj_er
    obtain ⟨w, hw⟩ := hB_ne i hi
    obtain ⟨y₂, hy₂⟩ := hB_ne j hj
    have hwy₂ : G.Adj w y₂ := hcrossB i hi j hj hji.symm w hw y₂ hy₂
    have huI := (mem_s1Set.mp huS).1
    have hucI := (mem_s1Set.mp huc).1
    have hwI := (mem_s2Set.mp hw).1
    have hy₂I := (mem_s2Set.mp hy₂).1
    have hiI := hLI i hi
    have hjI := hLI j hj
    have hci : c ≠ i := fun h => hcnotL (h.symm ▸ hi)
    have hcj : c ≠ j := fun h => hcnotL (h.symm ▸ hj)
    by_cases hucy2 : G.Adj uc y₂
    · exact no_subdividedClaw6_of_tree_le_five ht5
        (s1_adj huc) huuc.symm hucy2 (s1_adj huS) (s2_adj_right hy₂)
        (huLoc j hj hji y₂ hy₂)
        (fun h => s1_not_adj_I huS hcI hci h.symm)
        (fun h => s2_not_adj_I hy₂ hcI hca0 hcj h.symm)
        (s1_not_adj_I huc hiI hci.symm) (hIind hcI hiI hci)
        (s2_not_adj_I hy₂ hiI (hL_nea0 i hi) hji.symm)
        (s1_not_adj_I huc hjI hcj.symm) (hIind hcI hjI hcj)
        (s1_not_adj_I huS hjI hji) (hIind hiI hjI hji.symm)
        (I_ne_S hcI huI) (I_ne_S hcI hy₂I) (s2_ne_s1 (hL_nea0 j hj).symm hy₂ huS).symm
        (S_ne_I hucI hiI) hci (S_ne_I hy₂I hiI)
        (S_ne_I hucI hjI) hcj (S_ne_I huI hjI) hji.symm
    · by_cases hucw : G.Adj uc w
      · exact no_subdividedClaw6_of_tree_le_five ht5
          (s2_adj_right hw) hucw.symm hwy₂ (s1_adj huc) (s2_adj_right hy₂)
          hucy2
          (fun h => s1_not_adj_I huc hiI hci.symm h.symm)
          (fun h => s2_not_adj_I hy₂ hiI (hL_nea0 i hi) hji.symm h.symm)
          (s2_not_adj_I hw hcI hca0 hci) (hIind hiI hcI hci.symm)
          (s2_not_adj_I hy₂ hcI hca0 hcj)
          (s2_not_adj_I hw hjI (hL_nea0 j hj) hji) (hIind hiI hjI hji.symm)
          (s1_not_adj_I huc hjI hcj.symm) (hIind hcI hjI hcj)
          (I_ne_S hiI hucI) (I_ne_S hiI hy₂I) (s2_ne_s1 (hL_nea0 j hj).symm hy₂ huc).symm
          (S_ne_I hwI hcI) hci.symm (S_ne_I hy₂I hcI)
          (S_ne_I hwI hjI) hji.symm (S_ne_I hucI hjI) hcj
      · by_cases huw : G.Adj u w
        · exact no_P6_of_tree_le_five ht5
            (s1_adj huc).symm huuc.symm huw hwy₂ (s2_adj_right hy₂)
            (fun h => s1_not_adj_I huS hcI hci h.symm)
            (fun h => s2_not_adj_I hw hcI hca0 hci h.symm)
            (fun h => s2_not_adj_I hy₂ hcI hca0 hcj h.symm)
            (hIind hcI hjI hcj)
            hucw hucy2 (s1_not_adj_I huc hjI hcj.symm)
            (huLoc j hj hji y₂ hy₂) (s1_not_adj_I huS hjI hji)
            (s2_not_adj_I hw hjI (hL_nea0 j hj) hji)
            (I_ne_S hcI huI) (I_ne_S hcI hwI) (I_ne_S hcI hy₂I) hcj
            (s2_ne_s1 (hL_nea0 i hi).symm hw huc).symm (s2_ne_s1 (hL_nea0 j hj).symm hy₂ huc).symm
            (S_ne_I hucI hjI) (s2_ne_s1 (hL_nea0 j hj).symm hy₂ huS).symm (S_ne_I huI hjI) (S_ne_I hwI hjI)
        · exact no_P6_of_tree_le_five ht5
            (s1_adj huc).symm huuc.symm (s1_adj huS) (s2_adj_right hw).symm hwy₂
            (fun h => s1_not_adj_I huS hcI hci h.symm)
            (hIind hcI hiI hci)
            (fun h => s2_not_adj_I hw hcI hca0 hci h.symm)
            (fun h => s2_not_adj_I hy₂ hcI hca0 hcj h.symm)
            (s1_not_adj_I huc hiI hci.symm) hucw hucy2
            huw (huLoc j hj hji y₂ hy₂) (fun h => s2_not_adj_I hy₂ hiI (hL_nea0 i hi) hji.symm h.symm)
            (I_ne_S hcI huI) hci (I_ne_S hcI hwI) (I_ne_S hcI hy₂I)
            (S_ne_I hucI hiI) (s2_ne_s1 (hL_nea0 i hi).symm hw huc).symm
            (s2_ne_s1 (hL_nea0 j hj).symm hy₂ huc).symm
            (s2_ne_s1 (hL_nea0 i hi).symm hw huS).symm (s2_ne_s1 (hL_nea0 j hj).symm hy₂ huS).symm
            (I_ne_S hiI hy₂I)
  -- 3. If local `u ∈ S₁(i)` sees `v ∈ S₁(a₀)`, then `v` sees ALL `y ∈ B j` (`j ≠ i`).
  have h3 : ∀ i ∈ L_star, ∀ u, isLoc i u → ∀ v ∈ s1Set G I a₀, G.Adj u v →
      ∀ j ∈ L_star, j ≠ i → ∀ y ∈ s2Set G I a₀ j, G.Adj v y := by
    intro i hi u ⟨huS, huLoc⟩ v hvS huv j hj hji y hy
    by_contra hnvy
    have huI := (mem_s1Set.mp huS).1
    have hvI := (mem_s1Set.mp hvS).1
    have hyI := (mem_s2Set.mp hy).1
    have hiI := hLI i hi
    have hjI := hLI j hj
    exact no_P6_of_tree_le_five ht5
      (s1_adj huS).symm huv (s1_adj hvS) (s2_adj_left hy).symm (s2_adj_right hy)
      (fun h => s1_not_adj_I hvS hiI (hL_nea0 i hi) h.symm)
      (hIind hiI ha₀I (hL_nea0 i hi))
      (fun h => s2_not_adj_I hy hiI (hL_nea0 i hi) hji.symm h.symm)
      (hIind hiI hjI hji.symm)
      (s1_not_adj_I huS ha₀I (hL_nea0 i hi).symm) (huLoc j hj hji y hy) (s1_not_adj_I huS hjI hji)
      hnvy (s1_not_adj_I hvS hjI (hL_nea0 j hj)) (hIind ha₀I hjI (hL_nea0 j hj).symm)
      (I_ne_S hiI hvI) (hL_nea0 i hi) (I_ne_S hiI hyI) hji.symm
      (S_ne_I huI ha₀I) (s2_ne_s1 (hL_nea0 j hj).symm hy huS).symm (S_ne_I huI hjI)
      (s2_ne_s1 (hL_nea0 j hj).symm hy hvS).symm (S_ne_I hvI hjI) (hL_nea0 j hj).symm
  -- 4. At most ONE `i ∈ L_star` has a local `u ∈ S₁(i)` adjacent to `S₁(a₀)`.
  have h4 : ∀ i₁ ∈ L_star, ∀ i₂ ∈ L_star, i₁ ≠ i₂ →
      (∃ u₁, isLoc i₁ u₁ ∧ ∃ v₁ ∈ s1Set G I a₀, G.Adj u₁ v₁) →
      ¬(∃ u₂, isLoc i₂ u₂ ∧ ∃ v₂ ∈ s1Set G I a₀, G.Adj u₂ v₂) := by
    intro i₁ hi₁ i₂ hi₂ hi12 ⟨u₁, hu₁, v₁, hv₁, hu1v1⟩ ⟨u₂, hu₂, v₂, hv₂, hu2v2⟩
    have her2 : 0 < ((L_star.erase i₁).erase i₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi12.symm, hi₂⟩), Finset.card_erase_of_mem hi₁]
      omega
    obtain ⟨k, hk_er⟩ := Finset.card_pos.mp her2
    have hki2 := Finset.ne_of_mem_erase hk_er
    have hki1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk_er)
    have hk := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk_er)
    obtain ⟨y, hy⟩ := hB_ne k hk
    have hnu12 : ¬G.Adj u₁ u₂ := h1 i₁ hi₁ u₁ hu₁ i₂ hi₂ hi12.symm u₂ hu₂.1
    have hno_same : ∀ {v : α}, v ∈ s1Set G I a₀ → G.Adj u₁ v → G.Adj u₂ v → False := by
      intro v hv h1v h2v
      have hvy : G.Adj v y := h3 i₁ hi₁ u₁ hu₁ v hv h1v k hk hki1 y hy
      have hu₁I := (mem_s1Set.mp hu₁.1).1
      have hu₂I := (mem_s1Set.mp hu₂.1).1
      have hvI := (mem_s1Set.mp hv).1
      have hyI := (mem_s2Set.mp hy).1
      have hi₁I := hLI i₁ hi₁
      have hi₂I := hLI i₂ hi₂
      exact no_subdividedClaw6_of_tree_le_five ht5
        hvy h1v.symm h2v.symm (s1_adj hu₁.1) (s1_adj hu₂.1)
        hnu12 (fun h => hu₁.2 k hk hki1 y hy h.symm) (fun h => hu₂.2 k hk hki2 y hy h.symm)
        (s1_not_adj_I hv hi₁I (hL_nea0 i₁ hi₁)) (s2_not_adj_I hy hi₁I (hL_nea0 i₁ hi₁) hki1.symm)
        (s1_not_adj_I hu₂.1 hi₁I hi12)
        (s1_not_adj_I hv hi₂I (hL_nea0 i₂ hi₂)) (s2_not_adj_I hy hi₂I (hL_nea0 i₂ hi₂) hki2.symm)
        (s1_not_adj_I hu₁.1 hi₂I hi12.symm) (hIind hi₁I hi₂I hi12)
        (s2_ne_s1 (hL_nea0 k hk).symm hy hu₁.1) (s2_ne_s1 (hL_nea0 k hk).symm hy hu₂.1)
        (s1_ne_s1 hu₁.1 hu₂.1 hi12)
        (S_ne_I hvI hi₁I) (S_ne_I hyI hi₁I) (S_ne_I hu₂I hi₁I)
        (S_ne_I hvI hi₂I) (S_ne_I hyI hi₂I) (S_ne_I hu₁I hi₂I) hi12
    by_cases hv12 : v₁ = v₂
    · exact hno_same hv₁ hu1v1 (hv12.symm ▸ hu2v2)
    · have hnv1u2 : ¬G.Adj v₁ u₂ := fun h => hno_same hv₁ hu1v1 h.symm
      have hnv2u1 : ¬G.Adj u₁ v₂ := fun h => hno_same hv₂ h hu2v2
      have hv12_adj : G.Adj v₁ v₂ := s1_adj_of_max_indep hIind hImax ha₀I
        (mem_s1Set.mp hv₁).1 (mem_s1Set.mp hv₂).1 (mem_s1Set.mp hv₁).2 (mem_s1Set.mp hv₂).2 hv12
      have hu₁I := (mem_s1Set.mp hu₁.1).1
      have hu₂I := (mem_s1Set.mp hu₂.1).1
      have hv₁I := (mem_s1Set.mp hv₁).1
      have hv₂I := (mem_s1Set.mp hv₂).1
      have hi₁I := hLI i₁ hi₁
      have hi₂I := hLI i₂ hi₂
      exact no_P6_of_tree_le_five ht5
        (s1_adj hu₁.1).symm hu1v1 hv12_adj hu2v2.symm (s1_adj hu₂.1)
        (fun h => s1_not_adj_I hv₁ hi₁I (hL_nea0 i₁ hi₁) h.symm)
        (fun h => s1_not_adj_I hv₂ hi₁I (hL_nea0 i₁ hi₁) h.symm)
        (fun h => s1_not_adj_I hu₂.1 hi₁I hi12 h.symm) (hIind hi₁I hi₂I hi12)
        hnv2u1 hnu12 (s1_not_adj_I hu₁.1 hi₂I hi12.symm)
        hnv1u2 (s1_not_adj_I hv₁ hi₂I (hL_nea0 i₂ hi₂)) (s1_not_adj_I hv₂ hi₂I (hL_nea0 i₂ hi₂))
        (I_ne_S hi₁I hv₁I) (I_ne_S hi₁I hv₂I) (I_ne_S hi₁I hu₂I) hi12
        (s1_ne_s1 hu₁.1 hv₂ (hL_nea0 i₁ hi₁)) (s1_ne_s1 hu₁.1 hu₂.1 hi12) (S_ne_I hu₁I hi₂I)
        (s1_ne_s1 hv₁ hu₂.1 (hL_nea0 i₂ hi₂).symm) (S_ne_I hv₁I hi₂I) (S_ne_I hv₂I hi₂I)
  -- 5. In Branch 1 (`I_out = {c}`, `S₁(c)` misses `B`, `uc ~ u₀ ∈ S₁(a₀)`), NO star-leaf is S0-linked!
  have h5 : ∀ c ∈ (I.erase a₀) \ L_star,
      (∀ uc ∈ s1Set G I c, ∀ j ∈ L_star, ∀ y ∈ s2Set G I a₀ j, ¬G.Adj uc y) →
      (∃ uc ∈ s1Set G I c, ∃ u₀ ∈ s1Set G I a₀, G.Adj uc u₀) →
      ∀ i ∈ L_star, ¬(∃ u, isLoc i u ∧ ∃ v ∈ s1Set G I a₀, G.Adj u v) := by
    intro c hcOut hno_cB ⟨uc, huc, u₀, hu₀, hucu0⟩ i hi ⟨u, hu, v, hv, huv⟩
    have hcI := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hcOut).1
    have hca0 := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hcOut).1
    have hcnotL := (Finset.mem_sdiff.mp hcOut).2
    have hci : c ≠ i := fun h => hcnotL (h.symm ▸ hi)
    have her_pos : 0 < (L_star.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨j, hj_er⟩ := Finset.card_pos.mp her_pos
    have hj := Finset.mem_of_mem_erase hj_er
    have hji := Finset.ne_of_mem_erase hj_er
    obtain ⟨y, hy⟩ := hB_ne j hj
    have hcj : c ≠ j := fun h => hcnotL (h.symm ▸ hj)
    have hnuuc : ¬G.Adj u uc := h2 c hcOut uc huc i hi u hu
    have hno_same : ∀ {w : α}, w ∈ s1Set G I a₀ → G.Adj u w → G.Adj uc w → False := by
      intro w hw huw hucw
      have hwy : G.Adj w y := h3 i hi u hu w hw huw j hj hji y hy
      have huI := (mem_s1Set.mp hu.1).1
      have hucI := (mem_s1Set.mp huc).1
      have hwI := (mem_s1Set.mp hw).1
      have hyI := (mem_s2Set.mp hy).1
      have hiI := hLI i hi
      exact no_subdividedClaw6_of_tree_le_five ht5
        hwy huw.symm hucw.symm (s1_adj hu.1) (s1_adj huc)
        hnuuc (fun h => hu.2 j hj hji y hy h.symm) (fun h => hno_cB uc huc j hj y hy h.symm)
        (s1_not_adj_I hw hiI (hL_nea0 i hi)) (s2_not_adj_I hy hiI (hL_nea0 i hi) hji.symm)
        (s1_not_adj_I huc hiI hci.symm)
        (s1_not_adj_I hw hcI hca0) (s2_not_adj_I hy hcI hca0 hcj)
        (s1_not_adj_I hu.1 hcI hci) (hIind hiI hcI hci.symm)
        (s2_ne_s1 (hL_nea0 j hj).symm hy hu.1) (s2_ne_s1 (hL_nea0 j hj).symm hy huc)
        (s1_ne_s1 hu.1 huc hci.symm)
        (S_ne_I hwI hiI) (S_ne_I hyI hiI) (S_ne_I hucI hiI)
        (S_ne_I hwI hcI) (S_ne_I hyI hcI) (S_ne_I huI hcI) hci.symm
    by_cases hu0v : u₀ = v
    · exact hno_same hv huv (hu0v ▸ hucu0)
    · have hnu0u : ¬G.Adj u₀ u := fun h => hno_same hu₀ h.symm hucu0
      have hnvuc : ¬G.Adj uc v := fun h => hno_same hv huv h
      have hu0v_adj : G.Adj u₀ v := s1_adj_of_max_indep hIind hImax ha₀I
        (mem_s1Set.mp hu₀).1 (mem_s1Set.mp hv).1 (mem_s1Set.mp hu₀).2 (mem_s1Set.mp hv).2 hu0v
      have huI := (mem_s1Set.mp hu.1).1
      have hucI := (mem_s1Set.mp huc).1
      have hu₀I := (mem_s1Set.mp hu₀).1
      have hvI := (mem_s1Set.mp hv).1
      have hiI := hLI i hi
      exact no_P6_of_tree_le_five ht5
        (s1_adj huc).symm hucu0 hu0v_adj huv.symm (s1_adj hu.1)
        (fun h => s1_not_adj_I hu₀ hcI hca0 h.symm)
        (fun h => s1_not_adj_I hv hcI hca0 h.symm)
        (fun h => s1_not_adj_I hu.1 hcI hci h.symm) (hIind hcI hiI hci)
        hnvuc (fun h => hnuuc h.symm) (s1_not_adj_I huc hiI hci.symm)
        hnu0u (s1_not_adj_I hu₀ hiI (hL_nea0 i hi)) (s1_not_adj_I hv hiI (hL_nea0 i hi))
        (I_ne_S hcI hu₀I) (I_ne_S hcI hvI) (I_ne_S hcI huI) hci
        (s1_ne_s1 huc hv hca0) (s1_ne_s1 huc hu.1 hci) (S_ne_I hucI hiI)
        (s1_ne_s1 hu₀ hu.1 (hL_nea0 i hi).symm) (S_ne_I hu₀I hiI) (S_ne_I hvI hiI)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Helper for `m2_oneCluster_block_cover` when `s1Set G I i = ∅`. -/
private lemma m2_oneCluster_block_cover_empty {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h3 : 3 ≤ vertexConnectivity G)
    {I : Finset α}
    {a₀ i : α} (ha₀I : a₀ ∈ I) (hiI : i ∈ I) (hia0 : i ≠ a₀)
    (hBi_ne : (s2Set G I a₀ i).Nonempty)
    (hαBi : ∀ J : Finset α, J ⊆ s2Set G I a₀ i → G.IsIndepSet (J : Set α) → J.card ≤ 3)
    (Hglob_i : Finset α)
    (hi_nbhd : ∀ w : α, G.Adj i w → w ∈ s1Set G I i ∨ w ∈ s2Set G I a₀ i)
    (hS1_emp : s1Set G I i = ∅) :
    let Bi := s2Set G I a₀ i
    let Ai := Bi ∪ Hglob_i
    let Ui := Bi ∪ insert i (s1Set G I i)
    ∃ Ps : List (List α),
      1 ≤ Ps.length ∧ Ps.length ≤ 3 ∧
      Ps.flatten.Nodup ∧
      (∀ z, z ∈ Ps.flatten ↔ z ∈ Ui) ∧
      (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain G.Adj ∧
        P.head hP ∈ Ai ∧ P.getLast hP ∈ Ai ∧ (P.head hP ∈ Bi ∨ P.getLast hP ∈ Bi)) := by
  classical
  intro Bi Ai Ui
  obtain ⟨Qs, hQsLen, hQsNd, hQsMem, hQsPr⟩ := indep_pathCover_subset G Bi (k := 3) (by omega) hαBi
  have hQs_ne : Qs ≠ [] := by
    intro h0; obtain ⟨x, hx⟩ := hBi_ne
    have := (hQsMem x).mpr hx; simp [h0] at this
  have hBi3 : 3 ≤ Bi.card :=
    card_ge_three_of_isolated_block h3 (K := {i}) (F := Bi) (a₀ := a₀)
      ⟨i, Finset.mem_singleton_self i⟩ (by simp [hia0.symm])
      (fun h => (mem_s2Set.mp h).1 ha₀I)
      (Finset.disjoint_singleton_left.mpr (fun h => (mem_s2Set.mp h).1 hiI))
      (fun u hu w huw => by
        have rfl' := Finset.mem_singleton.mp hu; subst rfl'
        rcases hi_nbhd w huw with h1 | h2
        · rw [hS1_emp] at h1; exact (Finset.notMem_empty _ h1).elim
        · exact Or.inr h2)
  have hUi_eq : ∀ z, z ∈ Ui ↔ z ∈ Bi ∨ z = i := fun z => by
    simp only [Ui, Bi, hS1_emp, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
  match Qs with
  | [] => exact (hQs_ne rfl).elim
  | [Q₁] =>
    obtain ⟨hQ1ne, hQ1ch⟩ := hQsPr Q₁ List.mem_cons_self
    have hQ1nd : Q₁.Nodup := by simpa using hQsNd
    have hQ1mem : ∀ z, z ∈ Q₁ ↔ z ∈ Bi := fun z => by simpa using hQsMem z
    have hQ1len : 3 ≤ Q₁.length := by
      have : Q₁.length = Bi.card := by
        rw [← List.toFinset_card_of_nodup hQ1nd]; congr 1; ext z; simp [hQ1mem z]
      omega
    cases Q₁ with
    | nil => exact (hQ1ne rfl).elim
    | cons x t =>
      have htne : t ≠ [] := by intro h0; rw [h0] at hQ1len; simp at hQ1len
      have hxB : x ∈ Bi := (hQ1mem x).mp List.mem_cons_self
      have htsub : ∀ z ∈ t, z ∈ Bi := fun z hz => (hQ1mem z).mp (List.mem_cons_of_mem x hz)
      have htch : t.IsChain G.Adj := by
        cases t with | nil => exact (htne rfl).elim | cons y s => exact (List.isChain_cons_cons.mp hQ1ch).2
      let P₁ : List α := x :: i :: t
      have hi_notB : i ∉ Bi := fun h => (mem_s2Set.mp h).1 hiI
      have hP1nd : P₁.Nodup := by
        refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => hi_notB (htsub i h), (List.nodup_cons.mp hQ1nd).2⟩⟩
        rcases List.mem_cons.mp h with rfl | hxt
        · exact hi_notB hxB
        · exact (List.nodup_cons.mp hQ1nd).1 hxt
      have hP1ch : P₁.IsChain G.Adj := by
        refine List.isChain_cons_cons.mpr ⟨s2_adj_right hxB, ?_⟩
        cases hteq : t with
        | nil => exact (htne hteq).elim
        | cons y s =>
          exact List.isChain_cons_cons.mpr ⟨(s2_adj_right (htsub y (hteq.symm ▸ List.mem_cons_self))).symm, hteq ▸ htch⟩
      refine ⟨[P₁], by simp, by simp, by simpa using hP1nd, fun z => ?_, fun P hP => ?_⟩
      · rw [List.flatten_singleton, hUi_eq z, ← hQ1mem z]
        simp only [P₁, List.mem_cons]; tauto
      · rw [List.mem_singleton.mp hP]
        refine ⟨List.cons_ne_nil _ _, hP1ch, Finset.mem_union_left _ hxB, ?_, Or.inl hxB⟩
        have hlast : P₁.getLast (List.cons_ne_nil _ _) = t.getLast htne := by
          dsimp only [P₁]; rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons htne]
        rw [hlast]; exact Finset.mem_union_left _ (htsub _ (List.getLast_mem htne))
  | [Q₁, Q₂] =>
    obtain ⟨hQ1ne, hQ1ch⟩ := hQsPr Q₁ List.mem_cons_self
    obtain ⟨hQ2ne, hQ2ch⟩ := hQsPr Q₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h12nd : (Q₁ ++ Q₂).Nodup := by simpa using hQsNd
    have h12mem : ∀ z, z ∈ Q₁ ∨ z ∈ Q₂ ↔ z ∈ Bi := fun z => by
      simpa [List.flatten_cons, List.mem_append] using hQsMem z
    have hQ1sub : ∀ z ∈ Q₁, z ∈ Bi := fun z hz => (h12mem z).mp (Or.inl hz)
    have hQ2sub : ∀ z ∈ Q₂, z ∈ Bi := fun z hz => (h12mem z).mp (Or.inr hz)
    have hi_notB : i ∉ Bi := fun h => (mem_s2Set.mp h).1 hiI
    let P₁ := Q₁ ++ (i :: Q₂)
    have hP1nd : P₁.Nodup := by
      have ⟨h1nd, h2nd, hd12⟩ := List.nodup_append.mp h12nd
      refine List.nodup_append.mpr ⟨h1nd, List.nodup_cons.mpr ⟨fun h => hi_notB (hQ2sub i h), h2nd⟩, fun a ha b hb hab => ?_⟩
      subst hab
      rcases List.mem_cons.mp hb with rfl | hb2
      · exact hi_notB (hQ1sub a ha)
      · exact hd12 a ha a hb2 rfl
    have hP1ch : P₁.IsChain G.Adj := by
      have hiQ2_ch : (i :: Q₂).IsChain G.Adj := by
        cases h2 : Q₂ with
        | nil => exact (hQ2ne h2).elim
        | cons y s =>
          exact List.isChain_cons_cons.mpr ⟨(s2_adj_right (hQ2sub y (h2.symm ▸ List.mem_cons_self))).symm, h2 ▸ hQ2ch⟩
      refine isChain_append_adj_of hQ1ch hiQ2_ch (fun _ _ => ?_)
      rw [List.head_cons]; exact s2_adj_right (hQ1sub _ (List.getLast_mem hQ1ne))
    have hP1ne : P₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hQ1ne _
    refine ⟨[P₁], by simp, by simp, by simpa using hP1nd, fun z => ?_, fun P hP => ?_⟩
    · rw [List.flatten_singleton, hUi_eq z, ← h12mem z]
      simp only [P₁, List.mem_append, List.mem_cons]; tauto
    · rw [List.mem_singleton.mp hP]
      have hh : P₁.head hP1ne ∈ Bi := by
        dsimp only [P₁]; rw [List.head_append_of_ne_nil hQ1ne]; exact hQ1sub _ (List.head_mem hQ1ne)
      have hl : P₁.getLast hP1ne ∈ Bi := by
        dsimp only [P₁]
        rw [List.getLast_append_of_ne_nil hP1ne (List.cons_ne_nil _ _), List.getLast_cons hQ2ne]
        exact hQ2sub _ (List.getLast_mem hQ2ne)
      exact ⟨hP1ne, hP1ch, Finset.mem_union_left _ hh, Finset.mem_union_left _ hl, Or.inl hh⟩
  | [Q₁, Q₂, Q₃] =>
    obtain ⟨hQ1ne, hQ1ch⟩ := hQsPr Q₁ List.mem_cons_self
    obtain ⟨hQ2ne, hQ2ch⟩ := hQsPr Q₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hQ3ne, hQ3ch⟩ := hQsPr Q₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h123nd : (Q₁ ++ (Q₂ ++ Q₃)).Nodup := by simpa [List.flatten_cons] using hQsNd
    have ⟨h1nd, h23nd, hd1_23⟩ := List.nodup_append.mp h123nd
    have ⟨h2nd, h3nd, hd23⟩ := List.nodup_append.mp h23nd
    have h123mem : ∀ z, z ∈ Q₁ ∨ z ∈ Q₂ ∨ z ∈ Q₃ ↔ z ∈ Bi := fun z => by
      simpa [List.flatten_cons, List.mem_append] using hQsMem z
    have hQ1sub : ∀ z ∈ Q₁, z ∈ Bi := fun z hz => (h123mem z).mp (Or.inl hz)
    have hQ2sub : ∀ z ∈ Q₂, z ∈ Bi := fun z hz => (h123mem z).mp (Or.inr (Or.inl hz))
    have hQ3sub : ∀ z ∈ Q₃, z ∈ Bi := fun z hz => (h123mem z).mp (Or.inr (Or.inr hz))
    have hi_notB : i ∉ Bi := fun h => (mem_s2Set.mp h).1 hiI
    let P₁ := Q₁ ++ (i :: Q₂)
    have hP1nd : P₁.Nodup := by
      refine List.nodup_append.mpr ⟨h1nd, List.nodup_cons.mpr ⟨fun h => hi_notB (hQ2sub i h), h2nd⟩, fun a ha b hb hab => ?_⟩
      subst hab
      rcases List.mem_cons.mp hb with rfl | hb2
      · exact hi_notB (hQ1sub a ha)
      · exact hd1_23 a ha a (List.mem_append_left _ hb2) rfl
    have hP1ch : P₁.IsChain G.Adj := by
      have hiQ2_ch : (i :: Q₂).IsChain G.Adj := by
        cases h2 : Q₂ with
        | nil => exact (hQ2ne h2).elim
        | cons y s =>
          exact List.isChain_cons_cons.mpr ⟨(s2_adj_right (hQ2sub y (h2.symm ▸ List.mem_cons_self))).symm, h2 ▸ hQ2ch⟩
      refine isChain_append_adj_of hQ1ch hiQ2_ch (fun _ _ => ?_)
      rw [List.head_cons]; exact s2_adj_right (hQ1sub _ (List.getLast_mem hQ1ne))
    have hP1ne : P₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hQ1ne _
    have hflat_nd : ([P₁, Q₃] : List (List α)).flatten.Nodup := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      refine List.nodup_append.mpr ⟨hP1nd, h3nd, fun a ha b hb hab => ?_⟩
      subst hab
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact hd1_23 a ha1 a (List.mem_append_right _ hb) rfl
      · rcases List.mem_cons.mp ha2 with rfl | ha2'
        · exact hi_notB (hQ3sub a hb)
        · exact hd23 a ha2' a hb rfl
    refine ⟨[P₁, Q₃], by simp, by simp, hflat_nd, fun z => ?_, fun P hP => ?_⟩
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, P₁, List.mem_cons]
      rw [hUi_eq z, ← h123mem z]; tauto
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · have hh : P₁.head hP1ne ∈ Bi := by
          dsimp only [P₁]; rw [List.head_append_of_ne_nil hQ1ne]; exact hQ1sub _ (List.head_mem hQ1ne)
        have hl : P₁.getLast hP1ne ∈ Bi := by
          dsimp only [P₁]
          rw [List.getLast_append_of_ne_nil hP1ne (List.cons_ne_nil _ _), List.getLast_cons hQ2ne]
          exact hQ2sub _ (List.getLast_mem hQ2ne)
        exact ⟨hP1ne, hP1ch, Finset.mem_union_left _ hh, Finset.mem_union_left _ hl, Or.inl hh⟩
      · exact ⟨hQ3ne, hQ3ch, Finset.mem_union_left _ (hQ3sub _ (List.head_mem hQ3ne)),
          Finset.mem_union_left _ (hQ3sub _ (List.getLast_mem hQ3ne)), Or.inl (hQ3sub _ (List.head_mem hQ3ne))⟩
  | _ :: _ :: _ :: _ :: _ => simp at hQsLen; omega

/-- Helper for `m2_oneCluster_block_cover` when `S₁(i)` is nonempty and completely isolated inside `Ui`. -/
private lemma m2_oneCluster_block_cover_isol {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h3 : 3 ≤ vertexConnectivity G)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    {a₀ i : α} (ha₀I : a₀ ∈ I) (hiI : i ∈ I) (hia0 : i ≠ a₀)
    (hBi_ne : (s2Set G I a₀ i).Nonempty)
    (hαBi : ∀ J : Finset α, J ⊆ s2Set G I a₀ i → G.IsIndepSet (J : Set α) → J.card ≤ 3)
    (Hglob_i : Finset α)
    (hi_nbhd : ∀ w : α, G.Adj i w → w ∈ s1Set G I i ∨ w ∈ s2Set G I a₀ i)
    (hisol_S1 : ∀ u ∈ s1Set G I i, ∀ w : α, G.Adj u w → w ∈ insert i (s1Set G I i) ∨ w ∈ s2Set G I a₀ i)
    (hS1_ne : (s1Set G I i).Nonempty) :
    let Bi := s2Set G I a₀ i
    let Ai := Bi ∪ Hglob_i
    let Ui := Bi ∪ insert i (s1Set G I i)
    ∃ Ps : List (List α),
      1 ≤ Ps.length ∧ Ps.length ≤ 3 ∧
      Ps.flatten.Nodup ∧
      (∀ z, z ∈ Ps.flatten ↔ z ∈ Ui) ∧
      (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain G.Adj ∧
        P.head hP ∈ Ai ∧ P.getLast hP ∈ Ai ∧ (P.head hP ∈ Bi ∨ P.getLast hP ∈ Bi)) := by
  classical
  intro Bi Ai Ui
  let Ki : Finset α := insert i (s1Set G I i)
  have hKcl := s1Set_insert_clique hIind hImax hiI
  have hdisjBK : Disjoint Bi Ki := Finset.disjoint_left.mpr fun z hzB hzK => by
    rcases Finset.mem_insert.mp hzK with rfl | hzS
    · exact (mem_s2Set.mp hzB).1 hiI
    · exact s2_ne_s1 hia0.symm hzB hzS rfl
  obtain ⟨Qs, hQsLen, hQsNd, hQsMem, hQsPr⟩ := indep_pathCover_subset G Bi (k := 3) (by omega) hαBi
  have hQs_ne : Qs ≠ [] := by
    intro h0; obtain ⟨x, hx⟩ := hBi_ne
    have := (hQsMem x).mpr hx; simp [h0] at this
  have hBi3 : 3 ≤ Bi.card :=
    card_ge_three_of_isolated_block h3 (K := Ki) (F := Bi) (a₀ := a₀)
      ⟨i, Finset.mem_insert_self i _⟩
      (fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hia0 h1.symm
        · exact (mem_s1Set.mp h2).1 ha₀I)
      (fun h => (mem_s2Set.mp h).1 ha₀I) hdisjBK.symm (fun u hu w huw => by
        rcases Finset.mem_insert.mp hu with rfl | huS
        · rcases hi_nbhd w huw with h1 | h2
          · exact Or.inl (Finset.mem_insert_of_mem h1)
          · exact Or.inr h2
        · exact hisol_S1 u huS w huw)
  have hex_uw : ∃ u ∈ s1Set G I i, ∃ w ∈ Bi, G.Adj u w := by
    by_contra hnone; push Not at hnone
    have h3le1 : 3 ≤ ({i} : Finset α).card :=
      card_ge_three_of_isolated_block h3 (K := s1Set G I i) (F := {i}) (a₀ := a₀)
        hS1_ne (fun h => (mem_s1Set.mp h).1 ha₀I) (by simp [hia0.symm])
        (Finset.disjoint_singleton_right.mpr (fun h => (mem_s1Set.mp h).1 hiI))
        (fun u hu w huw => by
          rcases hisol_S1 u hu w huw with hK | hB
          · rcases Finset.mem_insert.mp hK with rfl | hS
            · exact Or.inr (Finset.mem_singleton_self _)
            · exact Or.inl hS
          · exact (hnone u hu w hB huw).elim)
    simp at h3le1
  obtain ⟨u, huS, w, hwB, huw⟩ := hex_uw
  have hui : u ≠ i := S_ne_I (mem_s1Set.mp huS).1 hiI
  obtain ⟨Li, hLine, hLind, hLich, hLimem, hLih, hLil⟩ :=
    clique_list_start_end hKcl (Finset.mem_insert_of_mem huS) (Finset.mem_insert_self i _) hui
  -- Helper: given `Q₁` (`w ∈ Q₁`) and `Q₂` disjoint from `Q₁`, splice `Li` at `w` into `Q₁ ++ Li ++ Q₂` (+ optional tail `C`)!
  have hsplice_pair : ∀ (Q₁ Q₂ : List α) (hQ1ne : Q₁ ≠ []) (hQ2ne : Q₂ ≠ []),
      Q₁.Nodup → Q₂.Nodup → (∀ z ∈ Q₁, z ∉ Q₂) →
      Q₁.IsChain G.Adj → Q₂.IsChain G.Adj →
      (∀ z ∈ Q₁, z ∈ Bi) → (∀ z ∈ Q₂, z ∈ Bi) → w ∈ Q₁ →
      ∃ Rs : List (List α), 1 ≤ Rs.length ∧ Rs.length ≤ 2 ∧ Rs.flatten.Nodup ∧
        (∀ z, z ∈ Rs.flatten ↔ z ∈ Q₁ ∨ z ∈ Q₂ ∨ z ∈ Ki) ∧
        (∀ P ∈ Rs, ∃ hP : P ≠ [], P.IsChain G.Adj ∧ P.head hP ∈ Bi ∧ P.getLast hP ∈ Bi) := by
    intro Q₁ Q₂ _ hQ2ne hQ1nd hQ2nd h12dj hQ1ch hQ2ch hQ1sub hQ2sub hwQ1
    obtain ⟨A, C, hQ1eq⟩ := List.append_of_mem hwQ1
    have hQ1eq' : Q₁ = (A ++ [w]) ++ C := by rw [hQ1eq]; simp [List.append_assoc]
    have hAw_ne : A ++ [w] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hAw_ch : (A ++ [w]).IsChain G.Adj := (List.isChain_append.mp (hQ1eq' ▸ hQ1ch)).1
    have hC_ch : C.IsChain G.Adj := (List.isChain_append.mp (hQ1eq' ▸ hQ1ch)).2.1
    have ⟨hAw_nd, hC_nd, hAwC_dj⟩ := List.nodup_append.mp (hQ1eq' ▸ hQ1nd)
    have hAw_sub : ∀ z ∈ A ++ [w], z ∈ Bi := fun z hz => hQ1sub z (by rw [hQ1eq']; exact List.mem_append_left _ hz)
    have hC_sub : ∀ z ∈ C, z ∈ Bi := fun z hz => hQ1sub z (by rw [hQ1eq']; exact List.mem_append_right _ hz)
    let P₁ := (A ++ [w]) ++ (Li ++ Q₂)
    have hLiQ2_ne : Li ++ Q₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hLine _
    have hP1ne : P₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hAw_ne _
    have hLiQ2_nd : (Li ++ Q₂).Nodup := List.nodup_append.mpr ⟨hLind, hQ2nd, fun a ha b hb hab => by
      subst hab; exact Finset.disjoint_left.mp hdisjBK (hQ2sub a hb) ((hLimem a).mp ha)⟩
    have hP1nd : P₁.Nodup := List.nodup_append.mpr ⟨hAw_nd, hLiQ2_nd, fun a ha b hb hab => by
      subst hab
      rcases List.mem_append.mp hb with hbL | hb2
      · exact Finset.disjoint_left.mp hdisjBK (hAw_sub a ha) ((hLimem a).mp hbL)
      · exact h12dj a (by rw [hQ1eq']; exact List.mem_append_left _ ha) hb2⟩
    have hLiQ2_ch : (Li ++ Q₂).IsChain G.Adj := isChain_append_adj_of hLich hQ2ch (fun _ _ => by
      rw [hLil]; exact (s2_adj_right (hQ2sub _ (List.head_mem hQ2ne))).symm)
    have hP1ch : P₁.IsChain G.Adj := isChain_append_adj_of hAw_ch hLiQ2_ch (fun _ _ => by
      rw [List.getLast_append_of_ne_nil hAw_ne (List.cons_ne_nil _ _), List.getLast_singleton,
        List.head_append_of_ne_nil hLine, hLih]
      exact huw.symm)
    have hP1h : P₁.head hP1ne ∈ Bi := by
      dsimp only [P₁]; rw [List.head_append_of_ne_nil hAw_ne]; exact hAw_sub _ (List.head_mem hAw_ne)
    have hP1l : P₁.getLast hP1ne ∈ Bi := by
      dsimp only [P₁]
      rw [List.getLast_append_of_ne_nil hP1ne hLiQ2_ne, List.getLast_append_of_ne_nil hLiQ2_ne hQ2ne]
      exact hQ2sub _ (List.getLast_mem hQ2ne)
    by_cases hCnil : C = []
    · refine ⟨[P₁], by simp, by simp, by simpa using hP1nd, fun z => ?_, fun P hP => ?_⟩
      · rw [List.flatten_singleton]
        have hQ1m : z ∈ Q₁ ↔ z ∈ A ∨ z ∈ [w] := by rw [hQ1eq', hCnil, List.append_nil, List.mem_append]
        simp only [P₁, List.mem_append, hLimem z, hQ1m]; dsimp only [Ki]
        constructor
        · rintro ((hzA | hzw) | (hzK | hz2))
          · exact Or.inl (Or.inl hzA)
          · exact Or.inl (Or.inr hzw)
          · exact Or.inr (Or.inr hzK)
          · exact Or.inr (Or.inl hz2)
        · rintro ((hzA | hzw) | hz2 | hzK)
          · exact Or.inl (Or.inl hzA)
          · exact Or.inl (Or.inr hzw)
          · exact Or.inr (Or.inr hz2)
          · exact Or.inr (Or.inl hzK)
      · rw [List.mem_singleton.mp hP]; exact ⟨hP1ne, hP1ch, hP1h, hP1l⟩
    · have hflat_nd : ([P₁, C] : List (List α)).flatten.Nodup := by
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        refine List.nodup_append.mpr ⟨hP1nd, hC_nd, fun a ha b hb hab => ?_⟩
        subst hab
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hAwC_dj a ha1 a hb rfl
        · rcases List.mem_append.mp ha2 with haL | haQ2
          · exact Finset.disjoint_left.mp hdisjBK (hC_sub a hb) ((hLimem a).mp haL)
          · exact h12dj a (by rw [hQ1eq']; exact List.mem_append_right _ hb) haQ2
      refine ⟨[P₁, C], by simp, by simp, hflat_nd, fun z => ?_, fun P hP => ?_⟩
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, P₁, hLimem z]
        have hQ1m : z ∈ Q₁ ↔ z ∈ A ∨ z ∈ [w] ∨ z ∈ C := by
          rw [hQ1eq', List.mem_append, List.mem_append]; exact or_assoc
        rw [hQ1m]; dsimp only [Ki]
        constructor
        · rintro (((hzA | hzw) | (hzK | hz2)) | hzC)
          · exact Or.inl (Or.inl hzA)
          · exact Or.inl (Or.inr (Or.inl hzw))
          · exact Or.inr (Or.inr hzK)
          · exact Or.inr (Or.inl hz2)
          · exact Or.inl (Or.inr (Or.inr hzC))
        · rintro ((hzA | hzw | hzC) | hz2 | hzK)
          · exact Or.inl (Or.inl (Or.inl hzA))
          · exact Or.inl (Or.inl (Or.inr hzw))
          · exact Or.inr hzC
          · exact Or.inl (Or.inr (Or.inr hz2))
          · exact Or.inl (Or.inr (Or.inl hzK))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl
        · exact ⟨hP1ne, hP1ch, hP1h, hP1l⟩
        · exact ⟨hCnil, hC_ch, hC_sub _ (List.head_mem hCnil), hC_sub _ (List.getLast_mem hCnil)⟩
  -- Now match `Qs` (`length ∈ {1, 2, 3}`).
  match Qs with
  | [] => exact (hQs_ne rfl).elim
  | [Q₁] =>
    obtain ⟨hQ1ne, hQ1ch⟩ := hQsPr Q₁ List.mem_cons_self
    have hQ1nd : Q₁.Nodup := by simpa using hQsNd
    have hQ1mem : ∀ z, z ∈ Q₁ ↔ z ∈ Bi := fun z => by simpa using hQsMem z
    have hQ1len : 3 ≤ Q₁.length := by
      have : Q₁.length = Bi.card := by
        rw [← List.toFinset_card_of_nodup hQ1nd]; congr 1; ext z; simp [hQ1mem z]
      omega
    obtain ⟨A, C, hQ1eq⟩ := List.append_of_mem ((hQ1mem w).mpr hwB)
    have hQ1eq' : Q₁ = (A ++ [w]) ++ C := by rw [hQ1eq]; simp [List.append_assoc]
    have hAw_ne : A ++ [w] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hAw_ch : (A ++ [w]).IsChain G.Adj := (List.isChain_append.mp (hQ1eq' ▸ hQ1ch)).1
    have hC_ch : C.IsChain G.Adj := (List.isChain_append.mp (hQ1eq' ▸ hQ1ch)).2.1
    have ⟨hAw_nd, hC_nd, hAwC_dj⟩ := List.nodup_append.mp (hQ1eq' ▸ hQ1nd)
    have hAw_sub : ∀ z ∈ A ++ [w], z ∈ Bi := fun z hz => (hQ1mem z).mp (by rw [hQ1eq']; exact List.mem_append_left _ hz)
    have hC_sub : ∀ z ∈ C, z ∈ Bi := fun z hz => (hQ1mem z).mp (by rw [hQ1eq']; exact List.mem_append_right _ hz)
    by_cases hCnil : C = []
    · -- `Q₁ = A ++ [w]` with `A ≠ []`: use `(w :: Li) ++ A.reverse`!
      have hAne : A ≠ [] := by
        intro hA0; rw [hQ1eq, hA0, hCnil] at hQ1len; simp at hQ1len
      have hA_ch : A.IsChain G.Adj := (List.isChain_append.mp hAw_ch).1
      have ⟨hAnd, _, hAw_dj⟩ := List.nodup_append.mp hAw_nd
      have hA_sub : ∀ z ∈ A, z ∈ Bi := fun z hz => hAw_sub z (List.mem_append_left _ hz)
      have hArev_ne : A.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hAne
      have hArev_ch : A.reverse.IsChain G.Adj := isChain_reverse_of hA_ch
      have hArev_nd : A.reverse.Nodup := List.nodup_reverse.mpr hAnd
      let P₁ := (w :: Li) ++ A.reverse
      have hw_notLi : w ∉ Li := fun h => Finset.disjoint_left.mp hdisjBK hwB ((hLimem w).mp h)
      have hwLi_nd : (w :: Li).Nodup := List.nodup_cons.mpr ⟨hw_notLi, hLind⟩
      have hwLi_ch : (w :: Li).IsChain G.Adj := by
        cases hLeq : Li with
        | nil => exact (hLine hLeq).elim
        | cons a t =>
          have hau : a = u := by have := hLih; simp [hLeq] at this; exact this
          exact List.isChain_cons_cons.mpr ⟨hau.symm ▸ huw.symm, hLeq ▸ hLich⟩
      have hP1nd : P₁.Nodup := List.nodup_append.mpr ⟨hwLi_nd, hArev_nd, fun a ha b hb hab => by
        subst hab
        have hbA : a ∈ A := List.mem_reverse.mp hb
        rcases List.mem_cons.mp ha with rfl | haL
        · exact hAw_dj a hbA a List.mem_cons_self rfl
        · exact Finset.disjoint_left.mp hdisjBK (hA_sub a hbA) ((hLimem a).mp haL)⟩
      have hP1ch : P₁.IsChain G.Adj := isChain_append_adj_of hwLi_ch hArev_ch (fun _ _ => by
        rw [List.getLast_cons hLine, hLil]
        exact (s2_adj_right (hA_sub _ (List.mem_reverse.mp (List.head_mem hArev_ne)))).symm)
      have hP1ne : P₁ ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
      refine ⟨[P₁], by simp, by simp, by simpa using hP1nd, fun z => ?_, fun P hP => ?_⟩
      · rw [List.flatten_singleton]
        have hQ1m : z ∈ Bi ↔ z ∈ A ∨ z = w := by rw [← hQ1mem z, hQ1eq', hCnil, List.append_nil, List.mem_append, List.mem_singleton]
        simp only [P₁, Ui, Finset.mem_union, List.mem_append, List.mem_cons, List.mem_reverse, hLimem z, hQ1m]
        constructor
        · rintro ((hzw | hzK) | hzA)
          · exact Or.inl (Or.inr hzw)
          · exact Or.inr hzK
          · exact Or.inl (Or.inl hzA)
        · rintro ((hzA | hzw) | hzK)
          · exact Or.inr hzA
          · exact Or.inl (Or.inl hzw)
          · exact Or.inl (Or.inr hzK)
      · rw [List.mem_singleton.mp hP]
        have hh : P₁.head hP1ne ∈ Bi := by dsimp only [P₁]; rw [List.head_append_of_ne_nil (List.cons_ne_nil _ _)]; exact hwB
        have hl : P₁.getLast hP1ne ∈ Bi := by
          dsimp only [P₁]; rw [List.getLast_append_of_ne_nil hP1ne hArev_ne]
          exact hA_sub _ (List.mem_reverse.mp (List.getLast_mem hArev_ne))
        exact ⟨hP1ne, hP1ch, Finset.mem_union_left _ hh, Finset.mem_union_left _ hl, Or.inl hh⟩
    · -- `C ≠ []`: `(A ++ [w]) ++ (Li ++ C)`!
      let P₁ := (A ++ [w]) ++ (Li ++ C)
      have hLiC_ne : Li ++ C ≠ [] := List.append_ne_nil_of_left_ne_nil hLine _
      have hP1ne : P₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hAw_ne _
      have hLiC_nd : (Li ++ C).Nodup := List.nodup_append.mpr ⟨hLind, hC_nd, fun a ha b hb hab => by
        subst hab; exact Finset.disjoint_left.mp hdisjBK (hC_sub a hb) ((hLimem a).mp ha)⟩
      have hP1nd : P₁.Nodup := List.nodup_append.mpr ⟨hAw_nd, hLiC_nd, fun a ha b hb hab => by
        subst hab
        rcases List.mem_append.mp hb with hbL | hbC
        · exact Finset.disjoint_left.mp hdisjBK (hAw_sub a ha) ((hLimem a).mp hbL)
        · exact hAwC_dj a ha a hbC rfl⟩
      have hLiC_ch : (Li ++ C).IsChain G.Adj := isChain_append_adj_of hLich hC_ch (fun _ _ => by
        rw [hLil]; exact (s2_adj_right (hC_sub _ (List.head_mem hCnil))).symm)
      have hP1ch : P₁.IsChain G.Adj := isChain_append_adj_of hAw_ch hLiC_ch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil hAw_ne (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil hLine, hLih]
        exact huw.symm)
      refine ⟨[P₁], by simp, by simp, by simpa using hP1nd, fun z => ?_, fun P hP => ?_⟩
      · rw [List.flatten_singleton]
        have hQ1m : z ∈ Bi ↔ z ∈ A ∨ z ∈ [w] ∨ z ∈ C := by
          rw [← hQ1mem z, hQ1eq', List.mem_append, List.mem_append]; exact or_assoc
        simp only [P₁, Ui, Finset.mem_union, List.mem_append, hLimem z, hQ1m]
        constructor
        · rintro ((hzA | hzw) | (hzK | hzC))
          · exact Or.inl (Or.inl hzA)
          · exact Or.inl (Or.inr (Or.inl hzw))
          · exact Or.inr hzK
          · exact Or.inl (Or.inr (Or.inr hzC))
        · rintro ((hzA | hzw | hzC) | hzK)
          · exact Or.inl (Or.inl hzA)
          · exact Or.inl (Or.inr hzw)
          · exact Or.inr (Or.inr hzC)
          · exact Or.inr (Or.inl hzK)
      · rw [List.mem_singleton.mp hP]
        have hh : P₁.head hP1ne ∈ Bi := by
          dsimp only [P₁]; rw [List.head_append_of_ne_nil hAw_ne]; exact hAw_sub _ (List.head_mem hAw_ne)
        have hl : P₁.getLast hP1ne ∈ Bi := by
          dsimp only [P₁]
          rw [List.getLast_append_of_ne_nil hP1ne hLiC_ne, List.getLast_append_of_ne_nil hLiC_ne hCnil]
          exact hC_sub _ (List.getLast_mem hCnil)
        exact ⟨hP1ne, hP1ch, Finset.mem_union_left _ hh, Finset.mem_union_left _ hl, Or.inl hh⟩
  | [Q₁, Q₂] =>
    obtain ⟨hQ1ne, hQ1ch⟩ := hQsPr Q₁ List.mem_cons_self
    obtain ⟨hQ2ne, hQ2ch⟩ := hQsPr Q₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h12nd : (Q₁ ++ Q₂).Nodup := by simpa using hQsNd
    have ⟨hQ1nd, hQ2nd, hd12⟩ := List.nodup_append.mp h12nd
    have h12mem : ∀ z, z ∈ Q₁ ∨ z ∈ Q₂ ↔ z ∈ Bi := fun z => by
      simpa [List.flatten_cons, List.mem_append] using hQsMem z
    have hQ1sub : ∀ z ∈ Q₁, z ∈ Bi := fun z hz => (h12mem z).mp (Or.inl hz)
    have hQ2sub : ∀ z ∈ Q₂, z ∈ Bi := fun z hz => (h12mem z).mp (Or.inr hz)
    rcases (h12mem w).mpr hwB with hw1 | hw2
    · obtain ⟨Rs, hR1, hR2, hRnd, hRmem, hRpr⟩ :=
        hsplice_pair Q₁ Q₂ hQ1ne hQ2ne hQ1nd hQ2nd (fun z hz1 hz2 => hd12 z hz1 z hz2 rfl)
          hQ1ch hQ2ch hQ1sub hQ2sub hw1
      exact ⟨Rs, hR1, by omega, hRnd, fun z => by
          rw [hRmem z]; dsimp only [Ui, Ki]; rw [Finset.mem_union, ← h12mem z]; exact or_assoc.symm,
        fun P hP => by obtain ⟨hne, hch, hh, hl⟩ := hRpr P hP; exact ⟨hne, hch, Finset.mem_union_left _ hh, Finset.mem_union_left _ hl, Or.inl hh⟩⟩
    · obtain ⟨Rs, hR1, hR2, hRnd, hRmem, hRpr⟩ :=
        hsplice_pair Q₂ Q₁ hQ2ne hQ1ne hQ2nd hQ1nd (fun z hz2 hz1 => hd12 z hz1 z hz2 rfl)
          hQ2ch hQ1ch hQ2sub hQ1sub hw2
      exact ⟨Rs, hR1, by omega, hRnd, fun z => by
          rw [hRmem z]; dsimp only [Ui, Ki]; rw [Finset.mem_union, ← h12mem z]
          constructor
          · rintro (h2 | h1 | hK)
            · exact Or.inl (Or.inr h2)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr hK
          · rintro ((h1 | h2) | hK)
            · exact Or.inr (Or.inl h1)
            · exact Or.inl h2
            · exact Or.inr (Or.inr hK),
        fun P hP => by obtain ⟨hne, hch, hh, hl⟩ := hRpr P hP; exact ⟨hne, hch, Finset.mem_union_left _ hh, Finset.mem_union_left _ hl, Or.inl hh⟩⟩
  | [Q₁, Q₂, Q₃] =>
    obtain ⟨hQ1ne, hQ1ch⟩ := hQsPr Q₁ List.mem_cons_self
    obtain ⟨hQ2ne, hQ2ch⟩ := hQsPr Q₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hQ3ne, hQ3ch⟩ := hQsPr Q₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h123nd : (Q₁ ++ (Q₂ ++ Q₃)).Nodup := by simpa [List.flatten_cons] using hQsNd
    have ⟨hQ1nd, h23nd, hd1_23⟩ := List.nodup_append.mp h123nd
    have ⟨hQ2nd, hQ3nd, hd23⟩ := List.nodup_append.mp h23nd
    have h123mem : ∀ z, z ∈ Q₁ ∨ z ∈ Q₂ ∨ z ∈ Q₃ ↔ z ∈ Bi := fun z => by
      simpa [List.flatten_cons, List.mem_append] using hQsMem z
    have hQ1sub : ∀ z ∈ Q₁, z ∈ Bi := fun z hz => (h123mem z).mp (Or.inl hz)
    have hQ2sub : ∀ z ∈ Q₂, z ∈ Bi := fun z hz => (h123mem z).mp (Or.inr (Or.inl hz))
    have hQ3sub : ∀ z ∈ Q₃, z ∈ Bi := fun z hz => (h123mem z).mp (Or.inr (Or.inr hz))
    have hfinish3 : ∀ (X Y Z : List α) (hXne : X ≠ []) (hYne : Y ≠ []) (hZne : Z ≠ []),
        X.Nodup → Y.Nodup → Z.Nodup →
        (∀ z ∈ X, z ∉ Y) → (∀ z ∈ X, z ∉ Z) → (∀ z ∈ Y, z ∉ Z) →
        X.IsChain G.Adj → Y.IsChain G.Adj → Z.IsChain G.Adj →
        (∀ z ∈ X, z ∈ Bi) → (∀ z ∈ Y, z ∈ Bi) → (∀ z ∈ Z, z ∈ Bi) →
        (∀ z, z ∈ X ∨ z ∈ Y ∨ z ∈ Z ↔ z ∈ Bi) → w ∈ X →
        ∃ Ps : List (List α), 1 ≤ Ps.length ∧ Ps.length ≤ 3 ∧ Ps.flatten.Nodup ∧
          (∀ z, z ∈ Ps.flatten ↔ z ∈ Ui) ∧
          (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain G.Adj ∧
            P.head hP ∈ Ai ∧ P.getLast hP ∈ Ai ∧ (P.head hP ∈ Bi ∨ P.getLast hP ∈ Bi)) := by
      intro X Y Z hXne hYne hZne hXnd hYnd hZnd hXY hXZ hYZ hXch hYch hZch hXsub hYsub hZsub hXYZmem hwX
      obtain ⟨Rs, hR1, hR2, hRnd, hRmem, hRpr⟩ :=
        hsplice_pair X Y hXne hYne hXnd hYnd hXY hXch hYch hXsub hYsub hwX
      have hflat_nd : (Z :: Rs).flatten.Nodup := by
        rw [List.flatten_cons]
        refine List.nodup_append.mpr ⟨hZnd, hRnd, fun a ha b hb hab => ?_⟩
        subst hab
        rcases (hRmem a).mp hb with hX | hY | hK
        · exact hXZ a hX ha
        · exact hYZ a hY ha
        · exact Finset.disjoint_left.mp hdisjBK (hZsub a ha) hK
      refine ⟨Z :: Rs, by simp, by simp; omega, hflat_nd, fun z => ?_, fun P hP => ?_⟩
      · rw [List.flatten_cons, List.mem_append, hRmem z]; dsimp only [Ui, Ki]; rw [Finset.mem_union, ← hXYZmem z]
        constructor
        · rintro (hZ | hX | hY | hK)
          · exact Or.inl (Or.inr (Or.inr hZ))
          · exact Or.inl (Or.inl hX)
          · exact Or.inl (Or.inr (Or.inl hY))
          · exact Or.inr hK
        · rintro ((hX | hY | hZ) | hK)
          · exact Or.inr (Or.inl hX)
          · exact Or.inr (Or.inr (Or.inl hY))
          · exact Or.inl hZ
          · exact Or.inr (Or.inr (Or.inr hK))
      · rcases List.mem_cons.mp hP with rfl | hPR
        · exact ⟨hZne, hZch, Finset.mem_union_left _ (hZsub _ (List.head_mem hZne)),
            Finset.mem_union_left _ (hZsub _ (List.getLast_mem hZne)), Or.inl (hZsub _ (List.head_mem hZne))⟩
        · obtain ⟨hne, hch, hh, hl⟩ := hRpr P hPR
          exact ⟨hne, hch, Finset.mem_union_left _ hh, Finset.mem_union_left _ hl, Or.inl hh⟩
    rcases (h123mem w).mpr hwB with hw1 | hw2 | hw3
    · exact hfinish3 Q₁ Q₂ Q₃ hQ1ne hQ2ne hQ3ne hQ1nd hQ2nd hQ3nd
        (fun z hz1 hz2 => hd1_23 z hz1 z (List.mem_append_left _ hz2) rfl)
        (fun z hz1 hz3 => hd1_23 z hz1 z (List.mem_append_right _ hz3) rfl)
        (fun z hz2 hz3 => hd23 z hz2 z hz3 rfl)
        hQ1ch hQ2ch hQ3ch hQ1sub hQ2sub hQ3sub h123mem hw1
    · exact hfinish3 Q₂ Q₁ Q₃ hQ2ne hQ1ne hQ3ne hQ2nd hQ1nd hQ3nd
        (fun z hz2 hz1 => hd1_23 z hz1 z (List.mem_append_left _ hz2) rfl)
        (fun z hz2 hz3 => hd23 z hz2 z hz3 rfl)
        (fun z hz1 hz3 => hd1_23 z hz1 z (List.mem_append_right _ hz3) rfl)
        hQ2ch hQ1ch hQ3ch hQ2sub hQ1sub hQ3sub (fun z => by rw [← h123mem z]; exact ⟨fun | Or.inl h => Or.inr (Or.inl h) | Or.inr (Or.inl h) => Or.inl h | Or.inr (Or.inr h) => Or.inr (Or.inr h), fun | Or.inl h => Or.inr (Or.inl h) | Or.inr (Or.inl h) => Or.inl h | Or.inr (Or.inr h) => Or.inr (Or.inr h)⟩) hw2
    · exact hfinish3 Q₃ Q₁ Q₂ hQ3ne hQ1ne hQ2ne hQ3nd hQ1nd hQ2nd
        (fun z hz3 hz1 => hd1_23 z hz1 z (List.mem_append_right _ hz3) rfl)
        (fun z hz3 hz2 => hd23 z hz2 z hz3 rfl)
        (fun z hz1 hz2 => hd1_23 z hz1 z (List.mem_append_left _ hz2) rfl)
        hQ3ch hQ1ch hQ2ch hQ3sub hQ1sub hQ2sub (fun z => by rw [← h123mem z]; exact ⟨fun | Or.inl h => Or.inr (Or.inr h) | Or.inr (Or.inl h) => Or.inl h | Or.inr (Or.inr h) => Or.inr (Or.inl h), fun | Or.inl h => Or.inr (Or.inl h) | Or.inr (Or.inl h) => Or.inr (Or.inr h) | Or.inr (Or.inr h) => Or.inl h⟩) hw3
  | _ :: _ :: _ :: _ :: _ => simp at hQsLen; omega

/-- Block path cover (`1 ≤ p ≤ 3`) for a star-leaf `i ∈ L_star` whose `S₁(i)` is either empty,
has a global vertex in `Hglob i`, or is completely isolated inside `U_i = B i ∪ insert i (S₁ i)`.
All subpath endpoints lie in `A i = B i ∪ Hglob i`, and every subpath has at least one endpoint in `B i`. -/
private lemma m2_oneCluster_block_cover {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h3 : 3 ≤ vertexConnectivity G)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    {a₀ i : α} (ha₀I : a₀ ∈ I) (hiI : i ∈ I) (hia0 : i ≠ a₀)
    (hBi_ne : (s2Set G I a₀ i).Nonempty)
    (hαBi : ∀ J : Finset α, J ⊆ s2Set G I a₀ i → G.IsIndepSet (J : Set α) → J.card ≤ 3)
    (Hglob_i : Finset α) (hHg_sub : Hglob_i ⊆ s1Set G I i)
    (hi_nbhd : ∀ w : α, G.Adj i w → w ∈ s1Set G I i ∨ w ∈ s2Set G I a₀ i)
    (hcase : s1Set G I i = ∅ ∨ Hglob_i.Nonempty ∨
      ∀ u ∈ s1Set G I i, ∀ w : α, G.Adj u w → w ∈ insert i (s1Set G I i) ∨ w ∈ s2Set G I a₀ i) :
    let Bi := s2Set G I a₀ i
    let Ai := Bi ∪ Hglob_i
    let Ui := Bi ∪ insert i (s1Set G I i)
    ∃ Ps : List (List α),
      1 ≤ Ps.length ∧ Ps.length ≤ 3 ∧
      Ps.flatten.Nodup ∧
      (∀ z, z ∈ Ps.flatten ↔ z ∈ Ui) ∧
      (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain G.Adj ∧
        P.head hP ∈ Ai ∧ P.getLast hP ∈ Ai ∧ (P.head hP ∈ Bi ∨ P.getLast hP ∈ Bi)) := by
  classical
  rcases hcase with hS1_emp | hHg_ne | hisol_S1
  · exact m2_oneCluster_block_cover_empty h3 ha₀I hiI hia0 hBi_ne hαBi Hglob_i hi_nbhd hS1_emp
  · -- Subcase B: `Hglob_i` nonempty! Attach clique `Ki` (from `i` to `g ∈ Hglob_i`) to `Q₁`.
    intro Bi Ai Ui
    let Ki : Finset α := insert i (s1Set G I i)
    have hKcl := s1Set_insert_clique hIind hImax hiI
    have hdisjBK : Disjoint Bi Ki := Finset.disjoint_left.mpr fun z hzB hzK => by
      rcases Finset.mem_insert.mp hzK with rfl | hzS
      · exact (mem_s2Set.mp hzB).1 hiI
      · exact s2_ne_s1 hia0.symm hzB hzS rfl
    obtain ⟨Qs, hQsLen, hQsNd, hQsMem, hQsPr⟩ := indep_pathCover_subset G Bi (k := 3) (by omega) hαBi
    have hQs_ne : Qs ≠ [] := by
      intro h0; obtain ⟨x, hx⟩ := hBi_ne
      have := (hQsMem x).mpr hx; simp [h0] at this
    obtain ⟨g, hg⟩ := hHg_ne
    have hgS : g ∈ s1Set G I i := hHg_sub hg
    have hig : i ≠ g := I_ne_S hiI (mem_s1Set.mp hgS).1
    obtain ⟨Li, hLine, hLind, hLich, hLimem, hLih, hLil⟩ :=
      clique_list_start_end hKcl (Finset.mem_insert_self i _) (Finset.mem_insert_of_mem hgS) hig
    rcases List.exists_cons_of_ne_nil hQs_ne with ⟨Q₁, Qrest, hQseq⟩
    rw [hQseq] at hQsLen hQsNd hQsMem hQsPr
    obtain ⟨hQ1ne, hQ1ch⟩ := hQsPr Q₁ List.mem_cons_self
    have hQsNd' : (Q₁ ++ Qrest.flatten).Nodup := by simpa only [List.flatten_cons] using hQsNd
    have ⟨hQ1nd, hQrest_nd, hQ1_rest_disj⟩ := List.nodup_append.mp hQsNd'
    have hQ1sub : ∀ z ∈ Q₁, z ∈ Bi := fun z hz => (hQsMem z).mp (by simp [List.flatten_cons, hz])
    have hQrest_sub : ∀ z ∈ Qrest.flatten, z ∈ Bi := fun z hz => (hQsMem z).mp (by simp [List.flatten_cons, hz])
    let P₁ := Q₁ ++ Li
    have hP1ne : P₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hQ1ne _
    have hP1nd : P₁.Nodup := List.nodup_append.mpr ⟨hQ1nd, hLind, fun a ha b hb hab => by
      subst hab; exact Finset.disjoint_left.mp hdisjBK (hQ1sub a ha) ((hLimem a).mp hb)⟩
    have hP1ch : P₁.IsChain G.Adj := isChain_append_adj_of hQ1ch hLich (fun _ _ => by
      rw [hLih]; exact s2_adj_right (hQ1sub _ (List.getLast_mem hQ1ne)))
    have hflat_nd : (P₁ :: Qrest).flatten.Nodup := by
      rw [List.flatten_cons]
      refine List.nodup_append.mpr ⟨hP1nd, hQrest_nd, fun a ha b hb hab => ?_⟩
      subst hab
      rcases List.mem_append.mp ha with ha1 | haL
      · exact hQ1_rest_disj a ha1 a hb rfl
      · exact Finset.disjoint_left.mp hdisjBK (hQrest_sub a hb) ((hLimem a).mp haL)
    refine ⟨P₁ :: Qrest, by simp, by simpa using hQsLen, hflat_nd, fun z => ?_, fun P hP => ?_⟩
    · rw [List.flatten_cons, List.mem_append, List.mem_append, hLimem z]
      have hzBi : z ∈ Q₁ ∨ z ∈ Qrest.flatten ↔ z ∈ Bi := by
        simpa [List.flatten_cons, List.mem_append] using hQsMem z
      simp only [Ui, Finset.mem_union]
      tauto
    · rcases List.mem_cons.mp hP with rfl | hPrest
      · have hh : P₁.head hP1ne ∈ Bi := by
          dsimp only [P₁]; rw [List.head_append_of_ne_nil hQ1ne]; exact hQ1sub _ (List.head_mem hQ1ne)
        have hl : P₁.getLast hP1ne ∈ Hglob_i := by
          dsimp only [P₁]; rw [List.getLast_append_of_ne_nil hP1ne hLine, hLil]; exact hg
        exact ⟨hP1ne, hP1ch, Finset.mem_union_left _ hh, Finset.mem_union_right _ hl, Or.inl hh⟩
      · obtain ⟨hPne, hPch⟩ := hQsPr P (List.mem_cons_of_mem _ hPrest)
        have hPsub : ∀ z ∈ P, z ∈ Bi := fun z hz => hQrest_sub z (List.mem_flatten.mpr ⟨P, hPrest, hz⟩)
        exact ⟨hPne, hPch, Finset.mem_union_left _ (hPsub _ (List.head_mem hPne)),
          Finset.mem_union_left _ (hPsub _ (List.getLast_mem hPne)), Or.inl (hPsub _ (List.head_mem hPne))⟩
  · -- Subcase C: `S₁(i)` isolated inside `Ui = Bi ∪ Ki`.
    by_cases hS1_emp : s1Set G I i = ∅
    · exact m2_oneCluster_block_cover_empty h3 ha₀I hiI hia0 hBi_ne hαBi Hglob_i hi_nbhd hS1_emp
    · exact m2_oneCluster_block_cover_isol h3 hIind hImax ha₀I hiI hia0 hBi_ne hαBi Hglob_i hi_nbhd
        hisol_S1 (Finset.nonempty_iff_ne_empty.mpr hS1_emp)

/-- Interleave per-leaf path buckets (`1 ≤ p_i ≤ 3`, `r = |L_star| ≥ 3`) into ONE single path `P_star`
starting in some `B_part b₁` and ending in some `B_part b₂`. -/
private lemma m2_oneCluster_stitch_star {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (L_star : Finset α) (hL3 : 3 ≤ L_star.card)
    (B_part A_part V_part : α → Finset α)
    (hVdisj : ∀ b₁ ∈ L_star, ∀ b₂ ∈ L_star, b₁ ≠ b₂ → Disjoint (V_part b₁) (V_part b₂))
    (hAcross : ∀ b₁ ∈ L_star, ∀ b₂ ∈ L_star, b₁ ≠ b₂ → ∀ u ∈ A_part b₁, ∀ v ∈ A_part b₂, G.Adj u v)
    (hcov : ∀ b ∈ L_star, ∃ Ps : List (List α),
      1 ≤ Ps.length ∧ Ps.length ≤ 3 ∧ Ps.flatten.Nodup ∧
      (∀ z, z ∈ Ps.flatten ↔ z ∈ V_part b) ∧
      (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain G.Adj ∧
        P.head hP ∈ A_part b ∧ P.getLast hP ∈ A_part b ∧
        (P.head hP ∈ B_part b ∨ P.getLast hP ∈ B_part b))) :
    ∃ (P_star : List α) (hP : P_star ≠ []),
      P_star.Nodup ∧ P_star.IsChain G.Adj ∧
      (∀ z, z ∈ P_star ↔ z ∈ L_star.biUnion V_part) ∧
      (∃ b₁ ∈ L_star, P_star.head hP ∈ B_part b₁) ∧
      (∃ b₂ ∈ L_star, P_star.getLast hP ∈ B_part b₂) := by
  classical
  let Llist := L_star.toList
  have hLlist_nd : Llist.Nodup := Finset.nodup_toList L_star
  let r := Llist.length
  have hr_eq : r = L_star.card := Finset.length_toList L_star
  have hr3 : 3 ≤ r := by omega
  let idxToLeaf (i : Fin r) : α := Llist[i.1]'i.2
  have hidx_mem : ∀ i : Fin r, idxToLeaf i ∈ L_star := fun i =>
    Finset.mem_toList.mp (List.getElem_mem i.2)
  have hidx_inj : ∀ i j : Fin r, idxToLeaf i = idxToLeaf j → i = j := fun i j heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hLlist_nd).mp heq)
  have hidx_surj : ∀ b ∈ L_star, ∃ i : Fin r, idxToLeaf i = b := fun b hb => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hb)
    exact ⟨⟨k, hk⟩, rfl⟩
  let buckets : Fin r → List (List α) := fun i => (hcov (idxToLeaf i) (hidx_mem i)).choose
  have hbuck_spec : ∀ i : Fin r,
      1 ≤ (buckets i).length ∧ (buckets i).length ≤ 3 ∧ (buckets i).flatten.Nodup ∧
      (∀ z, z ∈ (buckets i).flatten ↔ z ∈ V_part (idxToLeaf i)) ∧
      (∀ P ∈ buckets i, ∃ hP : P ≠ [], P.IsChain G.Adj ∧
        P.head hP ∈ A_part (idxToLeaf i) ∧ P.getLast hP ∈ A_part (idxToLeaf i) ∧
        (P.head hP ∈ B_part (idxToLeaf i) ∨ P.getLast hP ∈ B_part (idxToLeaf i))) :=
    fun i => (hcov (idxToLeaf i) (hidx_mem i)).choose_spec
  -- Check balance: `∀ i, 2 * p_i ≤ N + 1` since `r ≥ 3`, `1 ≤ p_j ≤ 3`.
  have hbal : ∀ i : Fin r, 2 * (buckets i).length ≤ (∑ j : Fin r, (buckets j).length) + 1 := by
    intro i
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin r => (buckets j).length) (Finset.mem_univ i)
    have hrest_ge : (Finset.univ.erase i).card ≤ ∑ j ∈ Finset.univ.erase i, (buckets j).length := by
      calc (Finset.univ.erase i).card
          = ∑ _j ∈ Finset.univ.erase i, 1 := by simp
        _ ≤ ∑ j ∈ Finset.univ.erase i, (buckets j).length :=
          Finset.sum_le_sum (fun j _ => (hbuck_spec j).1)
    have her_card : (Finset.univ.erase i).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hpi3 : (buckets i).length ≤ 3 := (hbuck_spec i).2.1
    omega
  obtain ⟨S, hSlen, hSch, _, hSfilt⟩ :=
    completeMultipartite_pathStitch buckets none hbal (fun _ h => by cases h)
  have hN_ge3 : 3 ≤ ∑ j : Fin r, (buckets j).length := by
    have hge : r ≤ ∑ j : Fin r, (buckets j).length := by
      calc r = (Finset.univ : Finset (Fin r)).card := by simp
        _ = ∑ _j : Fin r, 1 := by simp
        _ ≤ ∑ j : Fin r, (buckets j).length := Finset.sum_le_sum (fun j _ => (hbuck_spec j).1)
    omega
  have hSlen2 : 2 ≤ S.length := by omega
  have hSne : S ≠ [] := List.ne_nil_of_length_pos (by omega)
  -- Every tagged entry `p ∈ S` comes from `buckets p.1`.
  have hS_in_buck : ∀ p ∈ S, p.2 ∈ buckets p.1 := by
    intro p hp
    rw [← hSfilt p.1]
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp⟩, rfl⟩
  -- Decompose `S = p :: (mid ++ [q])` and independently orient `p` (head in `B`) and `q` (last in `B`)!
  rcases List.exists_cons_of_ne_nil hSne with ⟨p, t, hSeq⟩
  have htne : t ≠ [] := by intro h0; rw [hSeq, h0] at hSlen2; simp at hSlen2
  let mid := t.dropLast
  let q := t.getLast htne
  have ht_eq : t = mid ++ [q] := (List.dropLast_append_getLast htne).symm
  have hS_decomp : S = p :: (mid ++ [q]) := by rw [hSeq, ht_eq]
  have hpS : p ∈ S := hS_decomp.symm ▸ List.mem_cons_self
  have hqS : q ∈ S := hS_decomp.symm ▸ List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨hp_ne, hp_ch, hp_hA, hp_lA, hp_B⟩ := (hbuck_spec p.1).2.2.2.2 p.2 (hS_in_buck p hpS)
  obtain ⟨hq_ne, hq_ch, hq_hA, hq_lA, hq_B⟩ := (hbuck_spec q.1).2.2.2.2 q.2 (hS_in_buck q hqS)
  have hp'_ex : ∃ (pL : List α) (hne : pL ≠ []), pL.IsChain G.Adj ∧
      pL.head hne ∈ A_part (idxToLeaf p.1) ∧ pL.getLast hne ∈ A_part (idxToLeaf p.1) ∧
      pL.head hne ∈ B_part (idxToLeaf p.1) ∧ (∀ z, pL.count z = p.2.count z) := by
    by_cases h : p.2.head hp_ne ∈ B_part (idxToLeaf p.1)
    · exact ⟨p.2, hp_ne, hp_ch, hp_hA, hp_lA, h, fun _ => rfl⟩
    · exact ⟨p.2.reverse, List.reverse_ne_nil_iff.mpr hp_ne, isChain_reverse_of hp_ch,
        by rw [List.head_reverse]; exact hp_lA, by rw [List.getLast_reverse]; exact hp_hA,
        by rw [List.head_reverse]; exact hp_B.resolve_left h, fun z => count_reverse_eq p.2 z⟩
  have hq'_ex : ∃ (qL : List α) (hne : qL ≠ []), qL.IsChain G.Adj ∧
      qL.head hne ∈ A_part (idxToLeaf q.1) ∧ qL.getLast hne ∈ A_part (idxToLeaf q.1) ∧
      qL.getLast hne ∈ B_part (idxToLeaf q.1) ∧ (∀ z, qL.count z = q.2.count z) := by
    by_cases h : q.2.getLast hq_ne ∈ B_part (idxToLeaf q.1)
    · exact ⟨q.2, hq_ne, hq_ch, hq_hA, hq_lA, h, fun _ => rfl⟩
    · exact ⟨q.2.reverse, List.reverse_ne_nil_iff.mpr hq_ne, isChain_reverse_of hq_ch,
        by rw [List.head_reverse]; exact hq_lA, by rw [List.getLast_reverse]; exact hq_hA,
        by rw [List.getLast_reverse]; exact hq_B.resolve_right h, fun z => count_reverse_eq q.2 z⟩
  obtain ⟨pL, hpL_ne, hpL_ch, hpL_hA, hpL_lA, hpL_hB, hpL_cnt⟩ := hp'_ex
  obtain ⟨qL, hqL_ne, hqL_ch, hqL_hA, hqL_lA, hqL_lB, hqL_cnt⟩ := hq'_ex
  let p' : Fin r × List α := (p.1, pL)
  let q' : Fin r × List α := (q.1, qL)
  let S' : List (Fin r × List α) := p' :: (mid ++ [q'])
  have hS'ne : S' ≠ [] := List.cons_ne_nil _ _
  have hS'_fst : S'.map Prod.fst = S.map Prod.fst := by
    rw [hS_decomp]; simp [S', p', q']
  have hS'ch : S'.IsChain (fun a b => a.1 ≠ b.1) := by
    have haux : ∀ (L₁ L₂ : List (Fin r × List α)), L₁.map Prod.fst = L₂.map Prod.fst →
        L₂.IsChain (fun a b => a.1 ≠ b.1) → L₁.IsChain (fun a b => a.1 ≠ b.1) := by
      intro L₁
      induction L₁ with
      | nil => intros; exact List.isChain_nil
      | cons x xs ih =>
        intro L₂ heq hch
        cases L₂ with
        | nil => simp at heq
        | cons y ys =>
          cases xs with
          | nil => exact List.isChain_singleton _
          | cons x' xs' =>
            cases ys with
            | nil => simp at heq
            | cons y' ys' =>
              simp only [List.map_cons, List.cons.injEq] at heq
              obtain ⟨hxy, hxy', htail⟩ := heq
              have ⟨hyy', hys⟩ := List.isChain_cons_cons.mp hch
              exact List.isChain_cons_cons.mpr ⟨by rw [hxy, hxy']; exact hyy',
                ih (y' :: ys') (by simp [hxy', htail]) hys⟩
    exact haux S' S hS'_fst hSch
  have hS'path : ∀ x ∈ S', ∃ hne : x.2 ≠ [], x.2.IsChain G.Adj ∧
      x.2.head hne ∈ A_part (idxToLeaf x.1) ∧ x.2.getLast hne ∈ A_part (idxToLeaf x.1) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ⟨hpL_ne, hpL_ch, hpL_hA, hpL_lA⟩
    · rcases List.mem_append.mp hxt with hxmid | hxq
      · have hxS : x ∈ S := hS_decomp.symm ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hxmid)
        obtain ⟨hne, hch, hh, hl, _⟩ := (hbuck_spec x.1).2.2.2.2 x.2 (hS_in_buck x hxS)
        exact ⟨hne, hch, hh, hl⟩
      · rw [List.mem_singleton.mp hxq]
        exact ⟨hqL_ne, hqL_ch, hqL_hA, hqL_lA⟩
  obtain ⟨hflat_ne, hflat_ch, hflat_h, hflat_l⟩ :=
    flatten_tagged_multipartite_paths G (fun i => A_part (idxToLeaf i))
      (fun i j hij => hAcross _ (hidx_mem i) _ (hidx_mem j) (fun h => hij (hidx_inj i j h)))
      S' hS'ne hS'ch hS'path
  -- Prove `Nodup` and exact cover via `count_reverse_eq` + `tagged_flatten_count_le_one`!
  have hcnt_eq : ∀ z : α, (S'.map Prod.snd).flatten.count z = (S.map Prod.snd).flatten.count z := by
    intro z
    have h1 : (S'.map Prod.snd).flatten = pL ++ ((mid.map Prod.snd).flatten ++ qL) := by
      simp [S', p', q', List.flatten_append]
    have h2 : (S.map Prod.snd).flatten = p.2 ++ ((mid.map Prod.snd).flatten ++ q.2) := by
      rw [hS_decomp]; simp [List.flatten_append]
    rw [h1, h2, List.count_append, List.count_append, List.count_append, List.count_append,
      hpL_cnt z, hqL_cnt z]
  have hcnt_le := tagged_flatten_count_le_one buckets S hSfilt (fun i => (hbuck_spec i).2.2.1)
    (fun i j hij z hz1 hz2 =>
      Finset.disjoint_left.mp (hVdisj _ (hidx_mem i) _ (hidx_mem j) (fun h => hij (hidx_inj i j h)))
        ((hbuck_spec i).2.2.2.1 z |>.mp hz1) ((hbuck_spec j).2.2.2.1 z |>.mp hz2))
  have hflat_nd : (S'.map Prod.snd).flatten.Nodup :=
    List.nodup_iff_count_le_one.mpr (fun z => by rw [hcnt_eq z]; exact hcnt_le.1 z)
  have hflat_mem : ∀ z, z ∈ (S'.map Prod.snd).flatten ↔ z ∈ L_star.biUnion V_part := by
    intro z
    have hmem_S' : z ∈ (S'.map Prod.snd).flatten ↔ z ∈ (S.map Prod.snd).flatten := by
      rw [← List.count_pos_iff, ← List.count_pos_iff, hcnt_eq z]
    rw [hmem_S', hcnt_le.2 z, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨idxToLeaf i, hidx_mem i, (hbuck_spec i).2.2.2.1 z |>.mp hi⟩
    · rintro ⟨b, hb, hzV⟩
      obtain ⟨i, rfl⟩ := hidx_surj b hb
      exact ⟨i, (hbuck_spec i).2.2.2.1 z |>.mpr hzV⟩
  have hhead_B : (S'.map Prod.snd).flatten.head hflat_ne ∈ B_part (idxToLeaf p.1) := by
    rw [hflat_h]
    exact hpL_hB
  have hlast_B : (S'.map Prod.snd).flatten.getLast hflat_ne ∈ B_part (idxToLeaf q.1) := by
    rw [hflat_l]
    have hmq_ne : mid ++ [q'] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hslast : S'.getLast hS'ne = q' := by
      dsimp only [S']
      rw [List.getLast_cons hmq_ne, List.getLast_append_of_ne_nil hmq_ne (List.cons_ne_nil _ _),
        List.getLast_singleton]
    have haux : ∀ (x y : Fin r × List α) (hxy : x = y) (hx : x.2 ≠ []) (hy : y.2 ≠ []),
        x.2.getLast hx = y.2.getLast hy := by
      intro x y hxy _ _; subst hxy; rfl
    rw [haux (S'.getLast hS'ne) q' hslast _ hqL_ne]
    exact hqL_lB
  exact ⟨(S'.map Prod.snd).flatten, hflat_ne, hflat_nd, hflat_ch, hflat_mem,
    ⟨idxToLeaf p.1, hidx_mem p.1, hhead_B⟩, ⟨idxToLeaf q.1, hidx_mem q.1, hlast_B⟩⟩

/-- **Subcase M2-IIc (`1-Cluster Star`)**: directly constructs a spanning Hamiltonian path covering
both `Full Star` (`I_out = ∅`) and `r-Star + {c}` (`|I_out| = 1`, Branch 1 & Branch 2), including
exact absorption of a unique `S₁(a₀)`-linked local star-leaf if present. -/
private lemma m2_oneCluster_star_hasHamiltonianPath {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h3 : 3 ≤ vertexConnectivity G) (ht5 : largestInducedTreeSize G ≤ 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {a₀ : α} (ha₀I : a₀ ∈ I) {L_star : Finset α}
    (hLsub : L_star ⊆ I.erase a₀) (hL3 : 3 ≤ L_star.card)
    (hIout_le1 : ((I.erase a₀) \ L_star).card ≤ 1)
    (hB_ne : ∀ b ∈ L_star, (s2Set G I a₀ b).Nonempty)
    (hH₂_star : ∀ u v : α, (h2Graph G I).Adj u v → ∃ b ∈ L_star, ({u, v} : Finset α) = {a₀, b})
    (hcrossB : ∀ i ∈ L_star, ∀ j ∈ L_star, i ≠ j →
      ∀ x ∈ s2Set G I a₀ i, ∀ y ∈ s2Set G I a₀ j, G.Adj x y) :
    HasHamiltonianPath G := by
  classical
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) (by omega)
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let Iout : Finset α := (I.erase a₀) \ L_star
  let B (b : α) : Finset α := s2Set G I a₀ b
  let Hglob (i : α) : Finset α :=
    (s1Set G I i).filter (fun u => ∃ j ∈ L_star, j ≠ i ∧ ∃ y ∈ B j, G.Adj u y)
  let A (i : α) : Finset α := B i ∪ Hglob i
  let K0 : Finset α := insert a₀ (s1Set G I a₀)
  have hLI : ∀ b ∈ L_star, b ∈ I := fun b hb => Finset.mem_of_mem_erase (hLsub hb)
  have hL_nea0 : ∀ b ∈ L_star, b ≠ a₀ := fun b hb => Finset.ne_of_mem_erase (hLsub hb)
  have hGP := m2_oneCluster_global_props ht5 hIind hLsub hL3 hB_ne hcrossB
  have hLP := m2_oneCluster_local_props ht5 hIind hImax ha₀I hLsub hL3 hB_ne hcrossB
  -- Classify every `v ∉ I` (and every `w ∈ I`).
  have hI_part : ∀ w ∈ I, w = a₀ ∨ w ∈ L_star ∨ w ∈ Iout := fun w hwI => by
    by_cases hwa0 : w = a₀
    · exact Or.inl hwa0
    · by_cases hwL : w ∈ L_star
      · exact Or.inr (Or.inl hwL)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwa0, hwI⟩, hwL⟩))
  have hclass : ∀ v : α, v ∉ I →
      v ∈ s1Set G I a₀ ∨ (∃ j ∈ L_star, v ∈ s1Set G I j) ∨
      (∃ c ∈ Iout, v ∈ s1Set G I c) ∨ (∃ j ∈ L_star, v ∈ B j) := by
    intro v hvI
    have h1 := (indepNbhd_card_bounds ht5 hIind hImax hvI).1
    have h2 := hle2 v hvI
    by_cases hc1 : (indepNbhd G I v).card = 1
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
      have hwI := (mem_indepNbhd.mp (hw.symm ▸ Finset.mem_singleton_self w)).1
      rcases hI_part w hwI with rfl | hwL | hwOut
      · exact Or.inl (mem_s1Set.mpr ⟨hvI, hw⟩)
      · exact Or.inr (Or.inl ⟨w, hwL, mem_s1Set.mpr ⟨hvI, hw⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨w, hwOut, mem_s1Set.mpr ⟨hvI, hw⟩⟩))
    · obtain ⟨p, q, hpq, hMeq⟩ := exists_pair_of_card_eq_two (show (indepNbhd G I v).card = 2 by omega)
      have hpI := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_self p {q})).1
      have hqI := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
      obtain ⟨j, hj, heq⟩ := hH₂_star p q ⟨hpI, hqI, hpq, v, hvI, hMeq⟩
      exact Or.inr (Or.inr (Or.inr ⟨j, hj, mem_s2Set.mpr ⟨hvI, hMeq.trans heq⟩⟩))
  -- Neighborhood of any `i ∈ L_star` lies in `S₁(i) ∪ B i`.
  have hi_nbhd : ∀ i ∈ L_star, ∀ w : α, G.Adj i w → w ∈ s1Set G I i ∨ w ∈ B i := by
    intro i hi w hiw
    have hwI : w ∉ I := fun h => hIind (hLI i hi) h hiw.ne hiw
    rcases hclass w hwI with hw0 | ⟨j, _, hwj⟩ | ⟨c, hcOut, hwc⟩ | ⟨j, _, hwj⟩
    · exact (s1_not_adj_I hw0 (hLI i hi) (hL_nea0 i hi) hiw.symm).elim
    · by_cases hji : j = i
      · subst hji; exact Or.inl hwj
      · exact (s1_not_adj_I hwj (hLI i hi) (Ne.symm hji) hiw.symm).elim
    · have hci : i ≠ c := fun h => (Finset.mem_sdiff.mp hcOut).2 (h ▸ hi)
      exact (s1_not_adj_I hwc (hLI i hi) hci hiw.symm).elim
    · by_cases hji : j = i
      · subst hji; exact Or.inr hwj
      · exact (s2_not_adj_I hwj (hLI i hi) (hL_nea0 i hi) (Ne.symm hji) hiw.symm).elim
  -- Helper: a non-S0-linked leaf `i ∈ L_star` with `Hglob i = ∅` has `S₁(i)` isolated inside `B i ∪ insert i (S₁ i)`.
  have hisol_of_not_S0 : ∀ i ∈ L_star, Hglob i = ∅ →
      (¬∃ u ∈ s1Set G I i, ∃ v ∈ s1Set G I a₀, G.Adj u v) →
      ∀ u ∈ s1Set G I i, ∀ w : α, G.Adj u w → w ∈ insert i (s1Set G I i) ∨ w ∈ B i := by
    intro i hi hHg0 hnoS0 u huS w huw
    have huLoc : u ∈ s1Set G I i ∧ ∀ j ∈ L_star, j ≠ i → ∀ y ∈ B j, ¬G.Adj u y := by
      refine ⟨huS, fun j hj hji y hy huy => ?_⟩
      have hm : u ∈ Hglob i := Finset.mem_filter.mpr ⟨huS, j, hj, hji, y, hy, huy⟩
      rw [hHg0] at hm; exact Finset.notMem_empty u hm
    by_cases hwI : w ∈ I
    · by_cases hwi : w = i
      · subst hwi; exact Or.inl (Finset.mem_insert_self w _)
      · exact (s1_not_adj_I huS hwI hwi huw).elim
    · rcases hclass w hwI with hw0 | ⟨j, hj, hwj⟩ | ⟨c, hcOut, hwc⟩ | ⟨j, hj, hwj⟩
      · exact (hnoS0 ⟨u, huS, w, hw0, huw⟩).elim
      · by_cases hji : j = i
        · subst hji; exact Or.inl (Finset.mem_insert_of_mem hwj)
        · exact (hLP.1 i hi u huLoc j hj hji w hwj huw).elim
      · exact (hLP.2.1 c hcOut w hwc i hi u huLoc huw).elim
      · by_cases hji : j = i
        · subst hji; exact Or.inr hwj
        · exact (huLoc.2 j hj hji w hwj huw).elim
  -- Helper: build `P_star` covering `V \ (K0 ∪ (if Iout = {c} then Kc else ∅))` AND `L_top` covering `K0` (and `K_{i*}` if S0-linked)!
  -- Specifically, `build_top_and_star` covers ALL of `V \ (Iout ∪ Iout.biUnion S₁)` with ONE path `P_top_star`
  -- whose LAST vertex lies in `B b₂` for some `b₂ ∈ L_star` (and if NO S0-linked leaf exists, ALSO returns `P_star`
  -- alone starting in `B b₁` and ending in `B b₂`!).
  have hbuild_noS0 : (∀ i ∈ L_star, Hglob i = ∅ → ¬∃ u ∈ s1Set G I i, ∃ v ∈ s1Set G I a₀, G.Adj u v) →
      ∃ (P_star : List α) (hP : P_star ≠ []),
        P_star.Nodup ∧ P_star.IsChain G.Adj ∧
        (∀ z, z ∈ P_star ↔ z ∈ L_star.biUnion (fun b => B b ∪ insert b (s1Set G I b))) ∧
        (∃ b₁ ∈ L_star, P_star.head hP ∈ B b₁) ∧
        (∃ b₂ ∈ L_star, P_star.getLast hP ∈ B b₂) := by
    intro hnoAll
    let V_p (b : α) : Finset α := B b ∪ insert b (s1Set G I b)
    have hVdisj : ∀ b₁ ∈ L_star, ∀ b₂ ∈ L_star, b₁ ≠ b₂ → Disjoint (V_p b₁) (V_p b₂) := by
      intro b₁ hb₁ b₂ hb₂ hb12
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_union.mp hz1 with hB1 | hK1 <;> rcases Finset.mem_union.mp hz2 with hB2 | hK2
      · exact s2_ne_s2_of_not_mem (s2_comm hB1) hB2 (hL_nea0 b₁ hb₁) hb12 rfl
      · rcases Finset.mem_insert.mp hK2 with h2 | hS2
        · subst z; exact (mem_s2Set.mp hB1).1 (hLI b₂ hb₂)
        · exact s2_ne_s1 (hL_nea0 b₁ hb₁).symm hB1 hS2 rfl
      · rcases Finset.mem_insert.mp hK1 with h1 | hS1
        · subst z; exact (mem_s2Set.mp hB2).1 (hLI b₁ hb₁)
        · exact s2_ne_s1 (hL_nea0 b₂ hb₂).symm hB2 hS1 rfl
      · rcases Finset.mem_insert.mp hK1 with h1 | hS1 <;> rcases Finset.mem_insert.mp hK2 with h2 | hS2
        · exact hb12 (h1.symm.trans h2)
        · subst z; exact (mem_s1Set.mp hS2).1 (hLI b₁ hb₁)
        · subst z; exact (mem_s1Set.mp hS1).1 (hLI b₂ hb₂)
        · exact s1_ne_s1 hS1 hS2 hb12 rfl
    refine m2_oneCluster_stitch_star G L_star hL3 B A V_p hVdisj hGP.2.2 (fun b hb => ?_)
    refine m2_oneCluster_block_cover h3 hIind hImax ha₀I (hLI b hb) (hL_nea0 b hb) (hB_ne b hb)
      (hGP.1 b hb) (Hglob b) (Finset.filter_subset _ _) (hi_nbhd b hb) ?_
    by_cases hHg : (Hglob b).Nonempty
    · exact Or.inr (Or.inl hHg)
    · have hHg0 : Hglob b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hHg
      exact Or.inr (Or.inr (hisol_of_not_S0 b hb hHg0 (hnoAll b hb hHg0)))
  -- Helper when SOME unique `i* ∈ L_star` IS S0-linked: produces ONE path `P_main` covering `V \ (Iout ∪ S₁(Iout))`
  -- ending in some `B b₂` (`b₂ ∈ L_star`)!
  have hbuild_main :
      ∃ (P_main : List α) (hP : P_main ≠ []),
        P_main.Nodup ∧ P_main.IsChain G.Adj ∧
        (∀ z, z ∈ P_main ↔ z ∉ Iout ∧ ∀ c ∈ Iout, z ∉ s1Set G I c) ∧
        (∃ b₂ ∈ L_star, P_main.getLast hP ∈ B b₂) := by
    by_cases hexS0 : ∃ i ∈ L_star, Hglob i = ∅ ∧ ∃ u ∈ s1Set G I i, ∃ v ∈ s1Set G I a₀, G.Adj u v
    · obtain ⟨iS, hiS, hHg_iS, uS, huS, vS, hvS, huvS⟩ := hexS0
      have huS_loc : uS ∈ s1Set G I iS ∧ ∀ j ∈ L_star, j ≠ iS → ∀ y ∈ B j, ¬G.Adj uS y := by
        refine ⟨huS, fun j hj hji y hy huy => ?_⟩
        have hm : uS ∈ Hglob iS := Finset.mem_filter.mpr ⟨huS, j, hj, hji, y, hy, huy⟩
        rw [hHg_iS] at hm; exact Finset.notMem_empty uS hm
      -- Every other `b ≠ iS` is NOT S0-linked by `hLP.2.2.2.1`!
      have hother_noS0 : ∀ b ∈ L_star, b ≠ iS → Hglob b = ∅ →
          ¬∃ u ∈ s1Set G I b, ∃ v ∈ s1Set G I a₀, G.Adj u v := by
        intro b hb hbiS hHgb ⟨u, hu, v, hv, huv⟩
        have huLoc : u ∈ s1Set G I b ∧ ∀ j ∈ L_star, j ≠ b → ∀ y ∈ B j, ¬G.Adj u y := by
          refine ⟨hu, fun j hj hjb y hy huy => ?_⟩
          have hm : u ∈ Hglob b := Finset.mem_filter.mpr ⟨hu, j, hj, hjb, y, hy, huy⟩
          rw [hHgb] at hm; exact Finset.notMem_empty u hm
        exact hLP.2.2.2.1 iS hiS b hb hbiS.symm ⟨uS, huS_loc, vS, hvS, huvS⟩ ⟨u, huLoc, v, hv, huv⟩
      let V_p (b : α) : Finset α := if b = iS then B b else B b ∪ insert b (s1Set G I b)
      have hVdisj : ∀ b₁ ∈ L_star, ∀ b₂ ∈ L_star, b₁ ≠ b₂ → Disjoint (V_p b₁) (V_p b₂) := by
        intro b₁ hb₁ b₂ hb₂ hb12
        have hsub1 : V_p b₁ ⊆ B b₁ ∪ insert b₁ (s1Set G I b₁) := by
          dsimp only [V_p]; split_ifs
          · exact Finset.subset_union_left
          · exact Finset.Subset.refl _
        have hsub2 : V_p b₂ ⊆ B b₂ ∪ insert b₂ (s1Set G I b₂) := by
          dsimp only [V_p]; split_ifs
          · exact Finset.subset_union_left
          · exact Finset.Subset.refl _
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        rcases Finset.mem_union.mp (hsub1 hz1) with hB1 | hK1 <;>
          rcases Finset.mem_union.mp (hsub2 hz2) with hB2 | hK2
        · exact s2_ne_s2_of_not_mem (s2_comm hB1) hB2 (hL_nea0 b₁ hb₁) hb12 rfl
        · rcases Finset.mem_insert.mp hK2 with h2 | hS2
          · subst z; exact (mem_s2Set.mp hB1).1 (hLI b₂ hb₂)
          · exact s2_ne_s1 (hL_nea0 b₁ hb₁).symm hB1 hS2 rfl
        · rcases Finset.mem_insert.mp hK1 with h1 | hS1
          · subst z; exact (mem_s2Set.mp hB2).1 (hLI b₁ hb₁)
          · exact s2_ne_s1 (hL_nea0 b₂ hb₂).symm hB2 hS1 rfl
        · rcases Finset.mem_insert.mp hK1 with h1 | hS1 <;> rcases Finset.mem_insert.mp hK2 with h2 | hS2
          · exact hb12 (h1.symm.trans h2)
          · subst z; exact (mem_s1Set.mp hS2).1 (hLI b₁ hb₁)
          · subst z; exact (mem_s1Set.mp hS1).1 (hLI b₂ hb₂)
          · exact s1_ne_s1 hS1 hS2 hb12 rfl
      obtain ⟨P_star, hPstar_ne, hPstar_nd, hPstar_ch, hPstar_mem, ⟨b₁, hb₁, hPstar_h⟩, ⟨b₂, hb₂, hPstar_l⟩⟩ :=
        m2_oneCluster_stitch_star G L_star hL3 B A V_p hVdisj hGP.2.2 (fun b hb => by
          by_cases hbiS : b = iS
          · subst b
            simp only [V_p, ↓reduceIte]
            obtain ⟨Qs, hQsLen, hQsNd, hQsMem, hQsPr⟩ := indep_pathCover_subset G (B iS) (k := 3) (by omega) (hGP.1 iS hb)
            have hQs_ne : Qs ≠ [] := by
              intro h0; obtain ⟨x, hx⟩ := hB_ne iS hb
              have := (hQsMem x).mpr hx; simp [h0] at this
            refine ⟨Qs, List.length_pos_of_ne_nil hQs_ne, hQsLen, hQsNd, hQsMem, fun P hP => ?_⟩
            obtain ⟨hPne, hPch⟩ := hQsPr P hP
            have hPsub : ∀ z ∈ P, z ∈ B iS := fun z hz => (hQsMem z).mp (List.mem_flatten.mpr ⟨P, hP, hz⟩)
            exact ⟨hPne, hPch, Finset.mem_union_left _ (hPsub _ (List.head_mem hPne)),
              Finset.mem_union_left _ (hPsub _ (List.getLast_mem hPne)), Or.inl (hPsub _ (List.head_mem hPne))⟩
          · simp only [V_p, hbiS, ↓reduceIte]
            refine m2_oneCluster_block_cover h3 hIind hImax ha₀I (hLI b hb) (hL_nea0 b hb) (hB_ne b hb)
              (hGP.1 b hb) (Hglob b) (Finset.filter_subset _ _) (hi_nbhd b hb) ?_
            by_cases hHg : (Hglob b).Nonempty
            · exact Or.inr (Or.inl hHg)
            · have hHg0 : Hglob b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hHg
              exact Or.inr (Or.inr (hisol_of_not_S0 b hb hHg0 (hother_noS0 b hb hbiS hHg0))))
      -- Now prepend `L_iS` (clique `insert iS (S₁ iS)` ending at `uS`) ++ `L0` (clique `K0` from `vS` to `a₀`)!
      let KiS : Finset α := insert iS (s1Set G I iS)
      obtain ⟨LiS, hLiS_ne, hLiS_nd, hLiS_ch, hLiS_mem, hLiS_l⟩ :=
        clique_list_end (s1Set_insert_clique hIind hImax (hLI iS hiS)) (Finset.mem_insert_of_mem huS)
      obtain ⟨L0, hL0_ne, hL0_nd, hL0_ch, hL0_mem, hL0_h, hL0_l⟩ :=
        clique_list_start_end (s1Set_insert_clique hIind hImax ha₀I)
          (Finset.mem_insert_of_mem hvS) (Finset.mem_insert_self a₀ _) (S_ne_I (mem_s1Set.mp hvS).1 ha₀I)
      let P_main := LiS ++ (L0 ++ P_star)
      have hL0P_ne : L0 ++ P_star ≠ [] := List.append_ne_nil_of_left_ne_nil hL0_ne _
      have hPmain_ne : P_main ≠ [] := List.append_ne_nil_of_left_ne_nil hLiS_ne _
      have hdisj_K0_star : ∀ z, z ∈ K0 → z ∉ L_star.biUnion V_p := fun z hzK0 hzBi => by
        obtain ⟨b, hb, hzV⟩ := Finset.mem_biUnion.mp hzBi
        have hsub : V_p b ⊆ B b ∪ insert b (s1Set G I b) := by
          dsimp only [V_p]; split_ifs
          · exact Finset.subset_union_left
          · exact Finset.Subset.refl _
        rcases Finset.mem_insert.mp hzK0 with rfl | hzS0
        · rcases Finset.mem_union.mp (hsub hzV) with hB | hK
          · exact (mem_s2Set.mp hB).1 ha₀I
          · rcases Finset.mem_insert.mp hK with h1 | h2
            · exact hL_nea0 b hb h1.symm
            · exact (mem_s1Set.mp h2).1 ha₀I
        · rcases Finset.mem_union.mp (hsub hzV) with hB | hK
          · exact s2_ne_s1 (hL_nea0 b hb).symm hB hzS0 rfl
          · rcases Finset.mem_insert.mp hK with h1 | h2
            · subst z; exact (mem_s1Set.mp hzS0).1 (hLI b hb)
            · exact s1_ne_s1 hzS0 h2 (hL_nea0 b hb).symm rfl
      have hdisj_KiS_K0 : ∀ z, z ∈ KiS → z ∉ K0 := fun z hz1 hz2 => by
        rcases Finset.mem_insert.mp hz1 with h1 | hzS1 <;> rcases Finset.mem_insert.mp hz2 with h2 | hzS2
        · exact hL_nea0 iS hiS (h1.symm.trans h2)
        · subst z; exact (mem_s1Set.mp hzS2).1 (hLI iS hiS)
        · exact (mem_s1Set.mp hzS1).1 (h2.symm ▸ ha₀I)
        · exact s1_ne_s1 hzS1 hzS2 (hL_nea0 iS hiS) rfl
      have hdisj_KiS_star : ∀ z, z ∈ KiS → z ∉ L_star.biUnion V_p := fun z hz1 hzBi => by
        obtain ⟨b, hb, hzV⟩ := Finset.mem_biUnion.mp hzBi
        by_cases hbiS : b = iS
        · subst b; simp only [V_p, ↓reduceIte] at hzV
          rcases Finset.mem_insert.mp hz1 with h1 | hzS
          · subst z; exact (mem_s2Set.mp hzV).1 (hLI iS hb)
          · exact s2_ne_s1 (hL_nea0 iS hb).symm hzV hzS rfl
        · simp only [V_p, hbiS, ↓reduceIte] at hzV
          rcases Finset.mem_union.mp hzV with hB | hK
          · rcases Finset.mem_insert.mp hz1 with h1 | hzS
            · subst z; exact (mem_s2Set.mp hB).1 (hLI iS hiS)
            · exact s2_ne_s1 (hL_nea0 b hb).symm hB hzS rfl
          · rcases Finset.mem_insert.mp hz1 with h1 | hzS1 <;> rcases Finset.mem_insert.mp hK with h2 | hzS2
            · exact hbiS (h2.symm.trans h1)
            · subst z; exact (mem_s1Set.mp hzS2).1 (hLI iS hiS)
            · exact (mem_s1Set.mp hzS1).1 (h2.symm ▸ hLI b hb)
            · exact s1_ne_s1 hzS1 hzS2 (Ne.symm hbiS) rfl
      have hL0P_nd : (L0 ++ P_star).Nodup := List.nodup_append.mpr ⟨hL0_nd, hPstar_nd, fun a ha b hb hab => by
        subst hab; exact hdisj_K0_star a ((hL0_mem a).mp ha) ((hPstar_mem a).mp hb)⟩
      have hPmain_nd : P_main.Nodup := List.nodup_append.mpr ⟨hLiS_nd, hL0P_nd, fun a ha b hb hab => by
        subst hab
        rcases List.mem_append.mp hb with hb0 | hbP
        · exact hdisj_KiS_K0 a ((hLiS_mem a).mp ha) ((hL0_mem a).mp hb0)
        · exact hdisj_KiS_star a ((hLiS_mem a).mp ha) ((hPstar_mem a).mp hbP)⟩
      have hL0P_ch : (L0 ++ P_star).IsChain G.Adj := isChain_append_adj_of hL0_ch hPstar_ch (fun _ _ => by
        rw [hL0_l]; exact (s2_adj_left hPstar_h).symm)
      have hPmain_ch : P_main.IsChain G.Adj := isChain_append_adj_of hLiS_ch hL0P_ch (fun _ _ => by
        rw [hLiS_l, List.head_append_of_ne_nil hL0_ne, hL0_h]; exact huvS)
      have hPmain_mem : ∀ z, z ∈ P_main ↔ z ∉ Iout ∧ ∀ c ∈ Iout, z ∉ s1Set G I c := by
        intro z
        rw [List.mem_append, List.mem_append, hLiS_mem z, hL0_mem z, hPstar_mem z]
        constructor
        · rintro (hzKiS | hzK0 | hzBi)
          · refine ⟨fun hOut => ?_, fun c hcOut hzSc => ?_⟩
            · rcases Finset.mem_insert.mp hzKiS with rfl | hzS
              · exact (Finset.mem_sdiff.mp hOut).2 hiS
              · exact (mem_s1Set.mp hzS).1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hOut).1)
            · rcases Finset.mem_insert.mp hzKiS with h1 | hzS
              · subst z; exact (mem_s1Set.mp hzSc).1 (hLI iS hiS)
              · exact s1_ne_s1 hzS hzSc (fun h => (Finset.mem_sdiff.mp hcOut).2 (h ▸ hiS)) rfl
          · refine ⟨fun hOut => ?_, fun c hcOut hzSc => ?_⟩
            · rcases Finset.mem_insert.mp hzK0 with rfl | hzS
              · exact Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hOut).1 rfl
              · exact (mem_s1Set.mp hzS).1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hOut).1)
            · rcases Finset.mem_insert.mp hzK0 with rfl | hzS
              · exact (mem_s1Set.mp hzSc).1 ha₀I
              · exact s1_ne_s1 hzS hzSc (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hcOut).1).symm rfl
          · obtain ⟨b, hb, hzV⟩ := Finset.mem_biUnion.mp hzBi
            have hsub : V_p b ⊆ B b ∪ insert b (s1Set G I b) := by
              dsimp only [V_p]; split_ifs
              · exact Finset.subset_union_left
              · exact Finset.Subset.refl _
            refine ⟨fun hOut => ?_, fun c hcOut hzSc => ?_⟩
            · rcases Finset.mem_union.mp (hsub hzV) with hB | hK
              · exact (mem_s2Set.mp hB).1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hOut).1)
              · rcases Finset.mem_insert.mp hK with rfl | hS
                · exact (Finset.mem_sdiff.mp hOut).2 hb
                · exact (mem_s1Set.mp hS).1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hOut).1)
            · rcases Finset.mem_union.mp (hsub hzV) with hB | hK
              · exact s2_ne_s1 (hL_nea0 b hb).symm hB hzSc rfl
              · rcases Finset.mem_insert.mp hK with h1 | hS
                · subst z; exact (mem_s1Set.mp hzSc).1 (hLI b hb)
                · exact s1_ne_s1 hS hzSc (fun h => (Finset.mem_sdiff.mp hcOut).2 (h ▸ hb)) rfl
        · rintro ⟨hzNotOut, hzNotS1Out⟩
          by_cases hzI : z ∈ I
          · rcases hI_part z hzI with rfl | hzL | hzOut
            · exact Or.inr (Or.inl (Finset.mem_insert_self z _))
            · by_cases hziS : z = iS
              · subst hziS; exact Or.inl (Finset.mem_insert_self z _)
              · exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨z, hzL, by
                  simp only [V_p, hziS, ↓reduceIte]; exact Finset.mem_union_right _ (Finset.mem_insert_self z _)⟩))
            · exact (hzNotOut hzOut).elim
          · rcases hclass z hzI with hz0 | ⟨j, hj, hzj⟩ | ⟨c, hcOut, hzc⟩ | ⟨j, hj, hzj⟩
            · exact Or.inr (Or.inl (Finset.mem_insert_of_mem hz0))
            · by_cases hjiS : j = iS
              · subst hjiS; exact Or.inl (Finset.mem_insert_of_mem hzj)
              · exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, by
                  simp only [V_p, hjiS, ↓reduceIte]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hzj)⟩))
            · exact (hzNotS1Out c hcOut hzc).elim
            · exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, by
                dsimp only [V_p]; split_ifs
                · exact hzj
                · exact Finset.mem_union_left _ hzj⟩))
      have hPmain_l : P_main.getLast hPmain_ne ∈ B b₂ := by
        dsimp only [P_main]
        rw [List.getLast_append_of_ne_nil hPmain_ne hL0P_ne, List.getLast_append_of_ne_nil hL0P_ne hPstar_ne]
        exact hPstar_l
      exact ⟨P_main, hPmain_ne, hPmain_nd, hPmain_ch, hPmain_mem, ⟨b₂, hb₂, hPmain_l⟩⟩
    · -- No S0-linked leaf! Just prepend `L0` (ending at `a₀`) to `P_star`.
      push Not at hexS0
      obtain ⟨P_star, hPstar_ne, hPstar_nd, hPstar_ch, hPstar_mem, ⟨b₁, hb₁, hPstar_h⟩, ⟨b₂, hb₂, hPstar_l⟩⟩ :=
        hbuild_noS0 (fun i hi hHg0 ⟨u, hu, v, hv, huv⟩ => hexS0 i hi hHg0 u hu v hv huv)
      obtain ⟨L0, hL0_ne, hL0_nd, hL0_ch, hL0_mem, hL0_l⟩ :=
        clique_list_end (s1Set_insert_clique hIind hImax ha₀I) (Finset.mem_insert_self a₀ _)
      let P_main := L0 ++ P_star
      have hPmain_ne : P_main ≠ [] := List.append_ne_nil_of_left_ne_nil hL0_ne _
      have hPmain_nd : P_main.Nodup := List.nodup_append.mpr ⟨hL0_nd, hPstar_nd, fun a ha b hb hab => by
        subst hab
        obtain ⟨j, hj, haV⟩ := Finset.mem_biUnion.mp ((hPstar_mem a).mp hb)
        rcases Finset.mem_insert.mp ((hL0_mem a).mp ha) with rfl | haS0
        · rcases Finset.mem_union.mp haV with hB | hK
          · exact (mem_s2Set.mp hB).1 ha₀I
          · rcases Finset.mem_insert.mp hK with h1 | h2
            · exact hL_nea0 j hj h1.symm
            · exact (mem_s1Set.mp h2).1 ha₀I
        · rcases Finset.mem_union.mp haV with hB | hK
          · exact s2_ne_s1 (hL_nea0 j hj).symm hB haS0 rfl
          · rcases Finset.mem_insert.mp hK with h1 | h2
            · subst a; exact (mem_s1Set.mp haS0).1 (hLI j hj)
            · exact s1_ne_s1 haS0 h2 (hL_nea0 j hj).symm rfl⟩
      have hPmain_ch : P_main.IsChain G.Adj := isChain_append_adj_of hL0_ch hPstar_ch (fun _ _ => by
        rw [hL0_l]; exact (s2_adj_left hPstar_h).symm)
      have hPmain_mem : ∀ z, z ∈ P_main ↔ z ∉ Iout ∧ ∀ c ∈ Iout, z ∉ s1Set G I c := by
        intro z
        rw [List.mem_append, hL0_mem z, hPstar_mem z]
        constructor
        · rintro (hzK0 | hzBi)
          · refine ⟨fun hOut => ?_, fun c hcOut hzSc => ?_⟩
            · rcases Finset.mem_insert.mp hzK0 with rfl | hzS
              · exact Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hOut).1 rfl
              · exact (mem_s1Set.mp hzS).1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hOut).1)
            · rcases Finset.mem_insert.mp hzK0 with rfl | hzS
              · exact (mem_s1Set.mp hzSc).1 ha₀I
              · exact s1_ne_s1 hzS hzSc (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hcOut).1).symm rfl
          · obtain ⟨b, hb, hzV⟩ := Finset.mem_biUnion.mp hzBi
            refine ⟨fun hOut => ?_, fun c hcOut hzSc => ?_⟩
            · rcases Finset.mem_union.mp hzV with hB | hK
              · exact (mem_s2Set.mp hB).1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hOut).1)
              · rcases Finset.mem_insert.mp hK with rfl | hS
                · exact (Finset.mem_sdiff.mp hOut).2 hb
                · exact (mem_s1Set.mp hS).1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hOut).1)
            · rcases Finset.mem_union.mp hzV with hB | hK
              · exact s2_ne_s1 (hL_nea0 b hb).symm hB hzSc rfl
              · rcases Finset.mem_insert.mp hK with h1 | hS
                · subst z; exact (mem_s1Set.mp hzSc).1 (hLI b hb)
                · exact s1_ne_s1 hS hzSc (fun h => (Finset.mem_sdiff.mp hcOut).2 (h ▸ hb)) rfl
        · rintro ⟨hzNotOut, hzNotS1Out⟩
          by_cases hzI : z ∈ I
          · rcases hI_part z hzI with rfl | hzL | hzOut
            · exact Or.inl (Finset.mem_insert_self z _)
            · exact Or.inr (Finset.mem_biUnion.mpr ⟨z, hzL, Finset.mem_union_right _ (Finset.mem_insert_self z _)⟩)
            · exact (hzNotOut hzOut).elim
          · rcases hclass z hzI with hz0 | ⟨j, hj, hzj⟩ | ⟨c, hcOut, hzc⟩ | ⟨j, hj, hzj⟩
            · exact Or.inl (Finset.mem_insert_of_mem hz0)
            · exact Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_union_right _ (Finset.mem_insert_of_mem hzj)⟩)
            · exact (hzNotS1Out c hcOut hzc).elim
            · exact Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_union_left _ hzj⟩)
      have hPmain_l : P_main.getLast hPmain_ne ∈ B b₂ := by
        dsimp only [P_main]; rw [List.getLast_append_of_ne_nil hPmain_ne hPstar_ne]; exact hPstar_l
      exact ⟨P_main, hPmain_ne, hPmain_nd, hPmain_ch, hPmain_mem, ⟨b₂, hb₂, hPmain_l⟩⟩
  -- Now finish: `I_out = ∅` vs `I_out = {c}`!
  by_cases hIout_emp : Iout = ∅
  · obtain ⟨P_main, _, hPnd, hPch, hPmem, _⟩ := hbuild_main
    exact hasHamiltonianPath_of_chain P_main hPnd hPch (fun z =>
      (hPmem z).mpr ⟨by simp [hIout_emp], fun c hc => by simp [hIout_emp] at hc⟩)
  · obtain ⟨c, hcOut⟩ := Finset.nonempty_iff_ne_empty.mpr hIout_emp
    have hIout_eq : Iout = {c} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hcOut, fun d hd => Finset.card_le_one.mp hIout_le1 d hd c hcOut⟩
    have hcI := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hcOut).1
    have hca0 := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hcOut).1
    have hcnotL := (Finset.mem_sdiff.mp hcOut).2
    let Kc : Finset α := insert c (s1Set G I c)
    have hPmem_iff_notKc : ∀ z, (z ∉ Iout ∧ ∀ d ∈ Iout, z ∉ s1Set G I d) ↔ z ∉ Kc := fun z => by
      simp only [hIout_eq, Finset.mem_singleton, forall_eq, Kc, Finset.mem_insert]; tauto
    by_cases hBr2 : ∃ uc ∈ s1Set G I c, ∃ j₀ ∈ L_star, ∃ x₀ ∈ B j₀, G.Adj uc x₀
    · -- Branch 2: `uc` sees `x₀ ∈ B j₀` → `uc` sees ALL of `⋃ B j`! Return `P_main ++ L_c`!
      obtain ⟨uc, huc, j₀, hj₀, x₀, hx₀, hucx₀⟩ := hBr2
      have huc_step : ∀ {j₁ j₂ x₁ y₂ : α}, j₁ ∈ L_star → j₂ ∈ L_star → j₁ ≠ j₂ →
          x₁ ∈ B j₁ → y₂ ∈ B j₂ → G.Adj uc x₁ → G.Adj uc y₂ := by
        intro j₁ j₂ x₁ y₂ hj₁ hj₂ hj12 hx₁ hy₂ hucx₁
        by_contra hnucy₂
        have hx1y2 : G.Adj x₁ y₂ := hcrossB j₁ hj₁ j₂ hj₂ hj12 x₁ hx₁ y₂ hy₂
        have hucI := (mem_s1Set.mp huc).1
        have hx₁I := (mem_s2Set.mp hx₁).1
        have hy₂I := (mem_s2Set.mp hy₂).1
        have hj₁I := hLI j₁ hj₁
        have hj₂I := hLI j₂ hj₂
        have hcj1 : c ≠ j₁ := fun h => hcnotL (h.symm ▸ hj₁)
        have hcj2 : c ≠ j₂ := fun h => hcnotL (h.symm ▸ hj₂)
        exact no_subdividedClaw6_of_tree_le_five ht5
          (s2_adj_right hx₁) hucx₁.symm hx1y2 (s1_adj huc) (s2_adj_right hy₂)
          hnucy₂
          (fun h => s1_not_adj_I huc hj₁I hcj1.symm h.symm)
          (fun h => s2_not_adj_I hy₂ hj₁I (hL_nea0 j₁ hj₁) hj12 h.symm)
          (s2_not_adj_I hx₁ hcI hca0 hcj1) (hIind hj₁I hcI hcj1.symm)
          (s2_not_adj_I hy₂ hcI hca0 hcj2)
          (s2_not_adj_I hx₁ hj₂I (hL_nea0 j₂ hj₂) hj12.symm) (hIind hj₁I hj₂I hj12)
          (s1_not_adj_I huc hj₂I hcj2.symm) (hIind hcI hj₂I hcj2)
          (I_ne_S hj₁I hucI) (I_ne_S hj₁I hy₂I) (s2_ne_s1 (hL_nea0 j₂ hj₂).symm hy₂ huc).symm
          (S_ne_I hx₁I hcI) hcj1.symm (S_ne_I hy₂I hcI)
          (S_ne_I hx₁I hj₂I) hj12 (S_ne_I hucI hj₂I) hcj2
      have huc_allB : ∀ j ∈ L_star, ∀ y ∈ B j, G.Adj uc y := by
        intro j hj y hy
        by_cases hjj0 : j = j₀
        · subst hjj0
          have her_pos : 0 < (L_star.erase j).card := by rw [Finset.card_erase_of_mem hj]; omega
          obtain ⟨k, hk_er⟩ := Finset.card_pos.mp her_pos
          have hk := Finset.mem_of_mem_erase hk_er
          have hkj := Finset.ne_of_mem_erase hk_er
          obtain ⟨yk, hyk⟩ := hB_ne k hk
          have hucky := huc_step hj hk hkj.symm hx₀ hyk hucx₀
          exact huc_step hk hj hkj hyk hy hucky
        · exact huc_step hj₀ hj (Ne.symm hjj0) hx₀ hy hucx₀
      obtain ⟨P_main, hPmain_ne, hPmain_nd, hPmain_ch, hPmain_mem, ⟨b₂, hb₂, hPmain_l⟩⟩ := hbuild_main
      obtain ⟨Lc, hLc_ne, hLc_nd, hLc_ch, hLc_mem, hLc_h⟩ :=
        clique_list_start (s1Set_insert_clique hIind hImax hcI) (Finset.mem_insert_of_mem huc)
      let Q := P_main ++ Lc
      have hQnd : Q.Nodup := List.nodup_append.mpr ⟨hPmain_nd, hLc_nd, fun a ha b hb hab => by
        subst hab; exact ((hPmem_iff_notKc a).mp ((hPmain_mem a).mp ha)) ((hLc_mem a).mp hb)⟩
      have hQch : Q.IsChain G.Adj := isChain_append_adj_of hPmain_ch hLc_ch (fun _ _ => by
        rw [hLc_h]; exact (huc_allB b₂ hb₂ _ hPmain_l).symm)
      have hQcov : ∀ z : α, z ∈ Q := fun z => by
        by_cases hz : z ∈ Kc
        · exact List.mem_append_right _ ((hLc_mem z).mpr hz)
        · exact List.mem_append_left _ ((hPmain_mem z).mpr ((hPmem_iff_notKc z).mpr hz))
      exact hasHamiltonianPath_of_chain Q hQnd hQch hQcov
    · -- Branch 1: `S₁(c)` has NO edge to `⋃ B j`. Find `uc ∈ S₁(c)` adjacent to `u₀ ∈ S₁(a₀)`!
      push Not at hBr2
      have hc_pure : ∀ x : α, x ∉ I → G.Adj x c → indepNbhd G I x = {c} :=
        pureS1_of_no_h2_adj ht5 hIind hImax hle2 hcI (fun a hca => by
          obtain ⟨b, hb, heq⟩ := hH₂_star c a hca
          have hm : c ∈ ({a₀, b} : Finset α) := by rw [← heq]; exact Finset.mem_insert_self c {a}
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hca0 rfl
          · exact hcnotL hb)
      have ha₀_notKc : a₀ ∉ Kc := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hca0 h1.symm
        · exact (mem_s1Set.mp h2).1 ha₀I
      obtain ⟨uc, hucKc, u₀, hu0_notKc, hucu0⟩ :=
        exists_edge_of_connected_partition hconn (Finset.mem_insert_self c (s1Set G I c)) ha₀_notKc
      have huc : uc ∈ s1Set G I c := by
        rcases Finset.mem_insert.mp hucKc with rfl | hucS
        · exfalso
          have hu0I : u₀ ∉ I := fun h => hIind hcI h hucu0.ne hucu0
          exact hu0_notKc (Finset.mem_insert_of_mem (mem_s1Set.mpr ⟨hu0I, hc_pure u₀ hu0I hucu0.symm⟩))
        · exact hucS
      have hu0I : u₀ ∉ I := fun h => by
        have huc0 : u₀ = c := by
          have hm : u₀ ∈ indepNbhd G I uc := mem_indepNbhd.mpr ⟨h, hucu0⟩
          rw [(mem_s1Set.mp huc).2, Finset.mem_singleton] at hm; exact hm
        exact hu0_notKc (by subst huc0; exact Finset.mem_insert_self u₀ _)
      have hu0_S1a0 : u₀ ∈ s1Set G I a₀ := by
        rcases hclass u₀ hu0I with h0 | ⟨j, hj, hjS⟩ | ⟨d, hdOut, hdS⟩ | ⟨j, hj, hjB⟩
        · exact h0
        · exfalso
          by_cases hHg : u₀ ∈ Hglob j
          · have her_pos : 0 < (L_star.erase j).card := by rw [Finset.card_erase_of_mem hj]; omega
            obtain ⟨k, hk_er⟩ := Finset.card_pos.mp her_pos
            have hk := Finset.mem_of_mem_erase hk_er
            have hkj := Finset.ne_of_mem_erase hk_er
            obtain ⟨yk, hyk⟩ := hB_ne k hk
            have hu0yk : G.Adj u₀ yk := hGP.2.1 j hj u₀ hHg k hk hkj yk hyk
            have hucI := (mem_s1Set.mp huc).1
            have hykI := (mem_s2Set.mp hyk).1
            have hjI := hLI j hj
            have hkI := hLI k hk
            have hcj : c ≠ j := fun h => hcnotL (h.symm ▸ hj)
            have hck : c ≠ k := fun h => hcnotL (h.symm ▸ hk)
            exact no_subdividedClaw6_of_tree_le_five ht5
              (s1_adj hjS) hucu0.symm hu0yk (s1_adj huc) (s2_adj_right hyk)
              (hBr2 uc huc k hk yk hyk)
              (fun h => s1_not_adj_I huc hjI hcj.symm h.symm)
              (fun h => s2_not_adj_I hyk hjI (hL_nea0 j hj) hkj.symm h.symm)
              (s1_not_adj_I hjS hcI hcj) (hIind hjI hcI hcj.symm)
              (s2_not_adj_I hyk hcI hca0 hck)
              (s1_not_adj_I hjS hkI hkj) (hIind hjI hkI hkj.symm)
              (s1_not_adj_I huc hkI hck.symm) (hIind hcI hkI hck)
              (I_ne_S hjI hucI) (I_ne_S hjI hykI) (s2_ne_s1 (hL_nea0 k hk).symm hyk huc).symm
              (S_ne_I hu0I hcI) hcj.symm (S_ne_I hykI hcI)
              (S_ne_I hu0I hkI) hkj.symm (S_ne_I hucI hkI) hck
          · have hu0_loc : u₀ ∈ s1Set G I j ∧ ∀ k ∈ L_star, k ≠ j → ∀ y ∈ B k, ¬G.Adj u₀ y :=
              ⟨hjS, fun k hk hkj y hy h => hHg (Finset.mem_filter.mpr ⟨hjS, k, hk, hkj, y, hy, h⟩)⟩
            exact hLP.2.1 c hcOut uc huc j hj u₀ hu0_loc hucu0.symm
        · exfalso
          rw [hIout_eq, Finset.mem_singleton] at hdOut
          exact hu0_notKc (Finset.mem_insert_of_mem (hdOut ▸ hdS))
        · exact (hBr2 uc huc j hj u₀ hjB hucu0).elim
      -- By `hLP.2.2.2.2`, NO star-leaf is S0-linked! Build `P_star`, `L_c` (ending at `uc`), `L0` (from `u₀` to `a₀`)!
      have hnoAll : ∀ i ∈ L_star, Hglob i = ∅ → ¬∃ u ∈ s1Set G I i, ∃ v ∈ s1Set G I a₀, G.Adj u v := by
        intro i hi hHg0 ⟨u, hu, v, hv, huv⟩
        have huLoc : u ∈ s1Set G I i ∧ ∀ j ∈ L_star, j ≠ i → ∀ y ∈ B j, ¬G.Adj u y := by
          refine ⟨hu, fun j hj hji y hy huy => ?_⟩
          have hm : u ∈ Hglob i := Finset.mem_filter.mpr ⟨hu, j, hj, hji, y, hy, huy⟩
          rw [hHg0] at hm; exact Finset.notMem_empty u hm
        exact hLP.2.2.2.2 c hcOut hBr2 ⟨uc, huc, u₀, hu0_S1a0, hucu0⟩ i hi ⟨u, huLoc, v, hv, huv⟩
      obtain ⟨P_star, hPstar_ne, hPstar_nd, hPstar_ch, hPstar_mem, ⟨b₁, hb₁, hPstar_h⟩, _⟩ := hbuild_noS0 hnoAll
      obtain ⟨Lc, hLc_ne, hLc_nd, hLc_ch, hLc_mem, hLc_l⟩ :=
        clique_list_end (s1Set_insert_clique hIind hImax hcI) (Finset.mem_insert_of_mem huc)
      obtain ⟨L0, hL0_ne, hL0_nd, hL0_ch, hL0_mem, hL0_h, hL0_l⟩ :=
        clique_list_start_end (s1Set_insert_clique hIind hImax ha₀I)
          (Finset.mem_insert_of_mem hu0_S1a0) (Finset.mem_insert_self a₀ _) (S_ne_I hu0I ha₀I)
      let Q := Lc ++ (L0 ++ P_star)
      have hdisj_K0_star : ∀ z, z ∈ K0 → z ∉ L_star.biUnion (fun b => B b ∪ insert b (s1Set G I b)) := by
        intro z hzK0 hzBi
        obtain ⟨b, hb, hzV⟩ := Finset.mem_biUnion.mp hzBi
        rcases Finset.mem_insert.mp hzK0 with rfl | hzS0
        · rcases Finset.mem_union.mp hzV with hB | hK
          · exact (mem_s2Set.mp hB).1 ha₀I
          · rcases Finset.mem_insert.mp hK with h1 | h2
            · exact hL_nea0 b hb h1.symm
            · exact (mem_s1Set.mp h2).1 ha₀I
        · rcases Finset.mem_union.mp hzV with hB | hK
          · exact s2_ne_s1 (hL_nea0 b hb).symm hB hzS0 rfl
          · rcases Finset.mem_insert.mp hK with h1 | h2
            · subst z; exact (mem_s1Set.mp hzS0).1 (hLI b hb)
            · exact s1_ne_s1 hzS0 h2 (hL_nea0 b hb).symm rfl
      have hdisj_Kc_K0 : ∀ z, z ∈ Kc → z ∉ K0 := fun z hz1 hz2 => by
        rcases Finset.mem_insert.mp hz1 with rfl | hzS1 <;> rcases Finset.mem_insert.mp hz2 with h2 | hzS2
        · exact hca0 h2
        · exact (mem_s1Set.mp hzS2).1 hcI
        · exact (mem_s1Set.mp hzS1).1 (h2.symm ▸ ha₀I)
        · exact s1_ne_s1 hzS1 hzS2 hca0 rfl
      have hdisj_Kc_star : ∀ z, z ∈ Kc → z ∉ L_star.biUnion (fun b => B b ∪ insert b (s1Set G I b)) := by
        intro z hz1 hzBi
        obtain ⟨b, hb, hzV⟩ := Finset.mem_biUnion.mp hzBi
        rcases Finset.mem_insert.mp hz1 with rfl | hzSc
        · rcases Finset.mem_union.mp hzV with hB | hK
          · exact (mem_s2Set.mp hB).1 hcI
          · rcases Finset.mem_insert.mp hK with h1 | h2
            · exact hcnotL (h1.symm ▸ hb)
            · exact (mem_s1Set.mp h2).1 hcI
        · rcases Finset.mem_union.mp hzV with hB | hK
          · exact s2_ne_s1 (hL_nea0 b hb).symm hB hzSc rfl
          · rcases Finset.mem_insert.mp hK with h1 | h2
            · subst z; exact (mem_s1Set.mp hzSc).1 (hLI b hb)
            · exact s1_ne_s1 hzSc h2 (fun h => hcnotL (h.symm ▸ hb)) rfl
      have hL0P_nd : (L0 ++ P_star).Nodup := List.nodup_append.mpr ⟨hL0_nd, hPstar_nd, fun a ha b hb hab => by
        subst hab; exact hdisj_K0_star a ((hL0_mem a).mp ha) ((hPstar_mem a).mp hb)⟩
      have hQnd : Q.Nodup := List.nodup_append.mpr ⟨hLc_nd, hL0P_nd, fun a ha b hb hab => by
        subst hab
        rcases List.mem_append.mp hb with hb0 | hbP
        · exact hdisj_Kc_K0 a ((hLc_mem a).mp ha) ((hL0_mem a).mp hb0)
        · exact hdisj_Kc_star a ((hLc_mem a).mp ha) ((hPstar_mem a).mp hbP)⟩
      have hL0P_ch : (L0 ++ P_star).IsChain G.Adj := isChain_append_adj_of hL0_ch hPstar_ch (fun _ _ => by
        rw [hL0_l]; exact (s2_adj_left hPstar_h).symm)
      have hQch : Q.IsChain G.Adj := isChain_append_adj_of hLc_ch hL0P_ch (fun _ _ => by
        rw [hLc_l, List.head_append_of_ne_nil hL0_ne, hL0_h]; exact hucu0)
      have hQcov : ∀ z : α, z ∈ Q := fun z => by
        rw [List.mem_append, List.mem_append, hLc_mem z, hL0_mem z, hPstar_mem z]
        by_cases hzI : z ∈ I
        · rcases hI_part z hzI with rfl | hzL | hzOut
          · exact Or.inr (Or.inl (Finset.mem_insert_self z _))
          · exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨z, hzL, Finset.mem_union_right _ (Finset.mem_insert_self z _)⟩))
          · rw [hIout_eq, Finset.mem_singleton] at hzOut
            exact Or.inl (by subst hzOut; exact Finset.mem_insert_self z _)
        · rcases hclass z hzI with hz0 | ⟨j, hj, hzj⟩ | ⟨d, hdOut, hzd⟩ | ⟨j, hj, hzj⟩
          · exact Or.inr (Or.inl (Finset.mem_insert_of_mem hz0))
          · exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_union_right _ (Finset.mem_insert_of_mem hzj)⟩))
          · rw [hIout_eq, Finset.mem_singleton] at hdOut
            exact Or.inl (Finset.mem_insert_of_mem (hdOut ▸ hzd))
          · exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_union_left _ hzj⟩))
      exact hasHamiltonianPath_of_chain Q hQnd hQch hQcov


/-! ### Section 8: Headline Classification & `k3_m2_hasHamiltonianPath` -/

private lemma h2Adj_s2_nonempty {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {u v : α} (h : (h2Graph G I).Adj u v) :
    (s2Set G I u v).Nonempty := by
  obtain ⟨_, _, _, x, hxI, hxM⟩ := h
  exact ⟨x, mem_s2Set.mpr ⟨hxI, hxM⟩⟩

/-- Two vertex-disjoint edges in `H₂` yield a `P₄` in `H₂` (via Step 1.1 single-component connectivity). -/
private lemma m2_exists_P4_of_twoMatching {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hconn : G.Connected) (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {a₁ b₁ a₂ b₂ : α}
    (e₁ : (h2Graph G I).Adj a₁ b₁) (e₂ : (h2Graph G I).Adj a₂ b₂)
    (ha1a2 : a₁ ≠ a₂) (ha1b2 : a₁ ≠ b₂) (hb1a2 : b₁ ≠ a₂) (hb1b2 : b₁ ≠ b₂) :
    ∃ v₀ v₁ v₂ v₃ : α,
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      (h2Graph G I).Adj v₀ v₁ ∧ (h2Graph G I).Adj v₁ v₂ ∧ (h2Graph G I).Adj v₂ v₃ := by
  classical
  have ha1b1 : a₁ ≠ b₁ := e₁.ne
  have ha2b2 : a₂ ≠ b₂ := e₂.ne
  let S1 : Finset α := {a₁, b₁}
  let S2 : Finset α := {a₂, b₂}
  have hS12_disj : ∀ z, z ∈ S1 → z ∉ S2 := by
    intro z hz1 hz2
    simp only [S1, S2, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · exact ha1a2 h
    · exact ha1b2 h
    · exact hb1a2 h
    · exact hb1b2 h
  have hpartner1 : ∀ z ∈ S1, ∃ p ∈ S1, p ≠ z ∧ (h2Graph G I).Adj p z := by
    intro z hz
    simp only [S1, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨b₁, by simp [S1], ha1b1.symm, e₁.symm⟩
    · exact ⟨a₁, by simp [S1], ha1b1, e₁⟩
  have hpartner2 : ∀ z ∈ S2, ∃ p ∈ S2, z ≠ p ∧ (h2Graph G I).Adj z p := by
    intro z hz
    simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨b₂, by simp [S2], ha2b2, e₂⟩
    · exact ⟨a₂, by simp [S2], ha2b2.symm, e₂.symm⟩
  obtain ⟨wk⟩ := m2_single_component hconn ht5 hIind hImax hle2 e₁ e₂
  obtain ⟨Q, hQne, hQnd, hQch, hQh, hQl, hnoS, _, _, _⟩ :=
    exists_min_chain_rel (h2Graph G I).Adj (· ∈ S1) (· ∈ S2)
      ⟨wk.support, wk.support_ne_nil, wk.isChain_adj_support,
        by rw [Walk.head_support]; simp [S1], by rw [Walk.getLast_support]; simp [S2]⟩
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
  have hQ0S1 : Q[0] ∈ S1 := List.head_eq_getElem_zero hQne ▸ hQh
  have hQlastS2 : Q[Q.length - 1] ∈ S2 := List.getLast_eq_getElem hQne ▸ hQl
  have hQlen2 : 2 ≤ Q.length := by
    by_contra hlt
    have h1 : Q.length = 1 := by omega
    have h0S2 : Q[0] ∈ S2 := by simpa [h1] using hQlastS2
    exact hS12_disj Q[0] hQ0S1 h0S2
  have hQ_inj : ∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length), i ≠ j → Q[i] ≠ Q[j] :=
    fun i j hi hj hij heq => hij ((List.Nodup.getElem_inj_iff hQnd).mp heq)
  have hStep : ∀ (i : ℕ) (hi : i + 1 < Q.length), (h2Graph G I).Adj Q[i] Q[i + 1] :=
    fun i hi => List.isChain_iff_getElem.mp hQch i hi
  by_cases hlen4 : 4 ≤ Q.length
  · exact ⟨Q[0], Q[1], Q[2], Q[3],
      hQ_inj 0 1 (by omega) (by omega) (by omega),
      hQ_inj 0 2 (by omega) (by omega) (by omega),
      hQ_inj 0 3 (by omega) (by omega) (by omega),
      hQ_inj 1 2 (by omega) (by omega) (by omega),
      hQ_inj 1 3 (by omega) (by omega) (by omega),
      hQ_inj 2 3 (by omega) (by omega) (by omega),
      hStep 0 (by omega), hStep 1 (by omega), hStep 2 (by omega)⟩
  · by_cases hlen3 : Q.length = 3
    · obtain ⟨p₁, hp₁S1, hp₁Q0, ep₁⟩ := hpartner1 Q[0] hQ0S1
      have hp₁Q1 : p₁ ≠ Q[1] := fun h => hnoS 1 (by omega) (by omega) (h ▸ hp₁S1)
      have hp₁Q2 : p₁ ≠ Q[2] := fun h => hnoS 2 (by omega) (by omega) (h ▸ hp₁S1)
      exact ⟨p₁, Q[0], Q[1], Q[2], hp₁Q0, hp₁Q1, hp₁Q2,
        hQ_inj 0 1 (by omega) (by omega) (by omega),
        hQ_inj 0 2 (by omega) (by omega) (by omega),
        hQ_inj 1 2 (by omega) (by omega) (by omega),
        ep₁, hStep 0 (by omega), hStep 1 (by omega)⟩
    · have hlen2 : Q.length = 2 := by omega
      have hQ1S2 : Q[1] ∈ S2 := by simpa [hlen2] using hQlastS2
      obtain ⟨p₁, hp₁S1, hp₁Q0, ep₁⟩ := hpartner1 Q[0] hQ0S1
      obtain ⟨p₂, hp₂S2, hQ1p₂, ep₂⟩ := hpartner2 Q[1] hQ1S2
      have hp₁Q1 : p₁ ≠ Q[1] := fun h => hS12_disj p₁ hp₁S1 (h.symm ▸ hQ1S2)
      have hp₁p₂ : p₁ ≠ p₂ := fun h => hS12_disj p₁ hp₁S1 (h.symm ▸ hp₂S2)
      have hQ0p₂ : Q[0] ≠ p₂ := fun h => hS12_disj Q[0] hQ0S1 (h.symm ▸ hp₂S2)
      exact ⟨p₁, Q[0], Q[1], p₂, hp₁Q0, hp₁Q1, hp₁p₂,
        hQ_inj 0 1 (by omega) (by omega) (by omega), hQ0p₂, hQ1p₂,
        ep₁, hStep 0 (by omega), ep₂⟩

/-- Whenever `H₂` contains a `P₄` and `|I| ≥ 5`, `H₂` is either `K₃ + Star` (M2-Ib) or
`Double-Star` (M2-Ia), giving `HasHamiltonianPath G`. -/
private lemma m2_p4_hasHamiltonianPath {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h3 : 3 ≤ vertexConnectivity G) (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) → HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI5 : 5 ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {v₀ v₁ v₂ v₃ : α}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (e01 : (h2Graph G I).Adj v₀ v₁) (e12 : (h2Graph G I).Adj v₁ v₂) (e23 : (h2Graph G I).Adj v₂ v₃) :
    HasHamiltonianPath G := by
  classical
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  -- Oriented helper: `P₄ = (p₀, p₁, p₂, p₃)` with an extra leaf `w₀ ∈ I \ P₄` adjacent to `p₁`.
  have horiented : ∀ {p₀ p₁ p₂ p₃ w₀ : α},
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₀ ≠ p₃ → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      (h2Graph G I).Adj p₀ p₁ → (h2Graph G I).Adj p₁ p₂ → (h2Graph G I).Adj p₂ p₃ →
      w₀ ∈ I → w₀ ∉ ({p₀, p₁, p₂, p₃} : Finset α) → (h2Graph G I).Adj w₀ p₁ →
      HasHamiltonianPath G := by
    intro p₀ p₁ p₂ p₃ w₀ hp01 hp02 hp03 hp12 hp13 hp23 ep01 ep12 ep23 hw₀I hw₀_notP4 ew0
    have hp₀I : p₀ ∈ I := ep01.1
    have hp₁I : p₁ ∈ I := ep01.2.1
    have hp₂I : p₂ ∈ I := ep12.2.1
    have hp₃I : p₃ ∈ I := ep23.2.1
    let P4 : Finset α := {p₀, p₁, p₂, p₃}
    let Rest : Finset α := I \ P4
    have hall_deg : ∀ a ∈ I, ∃ b, (h2Graph G I).Adj a b :=
      m2_no_Iout_of_P4 hconn ht5 hIind hImax hle2 hp01 hp02 hp03 hp12 hp13 hp23 ep01 ep12 ep23
    have hRest_ne : ∀ u ∈ Rest, u ≠ p₀ ∧ u ≠ p₁ ∧ u ≠ p₂ ∧ u ≠ p₃ := by
      intro u hu
      have hnot := (Finset.mem_sdiff.mp hu).2
      simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hnot
      push Not at hnot
      exact hnot
    have hw₀Rest : w₀ ∈ Rest := Finset.mem_sdiff.mpr ⟨hw₀I, hw₀_notP4⟩
    have hw₀_ne := hRest_ne w₀ hw₀Rest
    -- Forbidden `H₂`-edges by `m2_no_P5`.
    have hno_03 : ¬(h2Graph G I).Adj p₀ p₃ := fun h03' =>
      m2_no_P5 ht5 hIind hw₀_ne.2.1 hw₀_ne.1 hw₀_ne.2.2.2 hw₀_ne.2.2.1
        hp01.symm hp13 hp12 hp03 hp02 hp23.symm ew0 ep01.symm h03' ep23.symm
    have hno_02 : ¬(h2Graph G I).Adj p₀ p₂ := fun h02' =>
      m2_no_P5 ht5 hIind hw₀_ne.2.1 hw₀_ne.1 hw₀_ne.2.2.1 hw₀_ne.2.2.2
        hp01.symm hp12 hp13 hp02 hp03 hp23 ew0 ep01.symm h02' ep23
    have hRest_att : ∀ u ∈ Rest, (h2Graph G I).Adj u p₁ ∨ (h2Graph G I).Adj u p₂ := by
      intro u hu
      rcases m2_p4_vertex_attach hconn ht5 hIind hImax hle2 hp01 hp02 hp03 hp12 hp13 hp23
        ep01 ep12 ep23 (hall_deg u (Finset.mem_sdiff.mp hu).1) with hP | ⟨_, hatt⟩
      · exact ((Finset.mem_sdiff.mp hu).2 hP).elim
      · exact hatt
    have hRest_no0 : ∀ u ∈ Rest, ¬(h2Graph G I).Adj u p₀ := fun u hu hu0 => by
      have hne := hRest_ne u hu
      exact m2_no_P5 ht5 hIind hne.1 hne.2.1 hne.2.2.1 hne.2.2.2
        hp01 hp02 hp03 hp12 hp13 hp23 hu0 ep01 ep12 ep23
    have hRest_no3 : ∀ u ∈ Rest, ¬(h2Graph G I).Adj u p₃ := fun u hu hu3 => by
      have hne := hRest_ne u hu
      exact m2_no_P5 ht5 hIind hp01 hp02 hp03 hne.1.symm
        hp12 hp13 hne.2.1.symm hp23 hne.2.2.1.symm hne.2.2.2.symm ep01 ep12 ep23 hu3.symm
    have hRest_notBoth : ∀ u ∈ Rest, ¬((h2Graph G I).Adj u p₁ ∧ (h2Graph G I).Adj u p₂) := by
      intro u hu ⟨hu1, hu2⟩
      have hne := hRest_ne u hu
      exact m2_no_P5 ht5 hIind hp01 hne.1.symm hp02 hp03
        hne.2.1.symm hp12 hp13 hne.2.2.1 hne.2.2.2 hp23 ep01 hu1.symm hu2 ep23
    have hRest_noEdge : ∀ u ∈ Rest, ∀ u' ∈ Rest, u ≠ u' → ¬(h2Graph G I).Adj u u' := by
      intro u hu u' hu' huu' hadj
      have hne := hRest_ne u hu
      have hne' := hRest_ne u' hu'
      rcases hRest_att u hu with hu1 | hu2
      · exact m2_no_P5 ht5 hIind huu'.symm hne'.2.1 hne'.2.2.1 hne'.2.2.2
          hne.2.1 hne.2.2.1 hne.2.2.2 hp12 hp13 hp23 hadj.symm hu1 ep12 ep23
      · exact m2_no_P5 ht5 hIind huu'.symm hne'.2.2.1 hne'.2.1 hne'.1
          hne.2.2.1 hne.2.1 hne.1 hp12.symm hp02.symm hp01.symm hadj.symm hu2 ep12.symm ep01.symm
    -- Split on whether `H₂.Adj p₁ p₃`: `K₃ + Star` vs `Double-Star`!
    by_cases h13' : (h2Graph G I).Adj p₁ p₃
    · -- `K₃ + Star` with triangle `{p₁, p₂, p₃}` and star leaves `L := insert p₀ Rest` at `p₁`!
      have hRest_no2 : ∀ u ∈ Rest, ¬(h2Graph G I).Adj u p₂ := fun u hu hu2 => by
        have hne := hRest_ne u hu
        exact m2_no_P5 ht5 hIind hp01 hp03 hp02 hne.1.symm
          hp13 hp12 hne.2.1.symm hp23.symm hne.2.2.2.symm hne.2.2.1.symm ep01 h13' ep23.symm hu2.symm
      have hRest_adj1 : ∀ u ∈ Rest, (h2Graph G I).Adj u p₁ := fun u hu =>
        (hRest_att u hu).resolve_right (hRest_no2 u hu)
      let L : Finset α := insert p₀ Rest
      have hLsub : L ⊆ I := Finset.insert_subset hp₀I Finset.sdiff_subset
      have hp1L : p₁ ∉ L := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hp01 h1.symm
        · exact (hRest_ne p₁ h2).2.1 rfl
      have hp2L : p₂ ∉ L := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hp02 h1.symm
        · exact (hRest_ne p₂ h2).2.2.1 rfl
      have hp3L : p₃ ∉ L := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hp03 h1.symm
        · exact (hRest_ne p₃ h2).2.2.2 rfl
      have hI_eq : I = insert p₁ (insert p₂ (insert p₃ L)) := by
        ext z
        simp only [L, Rest, P4, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro hzI
          by_cases h1 : z = p₁
          · exact Or.inl h1
          · by_cases h2 : z = p₂
            · exact Or.inr (Or.inl h2)
            · by_cases h3' : z = p₃
              · exact Or.inr (Or.inr (Or.inl h3'))
              · by_cases h0 : z = p₀
                · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hzI, by tauto⟩)))
        · rintro (rfl | rfl | rfl | rfl | ⟨hzI, _⟩) <;> assumption
      have hL2 : 2 ≤ L.card := by
        have hsub : ({p₀, w₀} : Finset α) ⊆ L := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz0 | hzw
          · subst z; exact Finset.mem_insert_self p₀ Rest
          · subst z; exact Finset.mem_insert_of_mem hw₀Rest
        exact (by rw [Finset.card_pair hw₀_ne.1.symm] : 2 ≤ ({p₀, w₀} : Finset α).card).trans
          (Finset.card_le_card hsub)
      have hB_ne : ∀ b ∈ L, (s2Set G I p₁ b).Nonempty := fun b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hbR
        · exact h2Adj_s2_nonempty ep01.symm
        · exact h2Adj_s2_nonempty (hRest_adj1 b hbR).symm
      have hH₂_only : ∀ u v : α, (h2Graph G I).Adj u v →
          ({u, v} : Finset α) = {p₁, p₂} ∨ ({u, v} : Finset α) = {p₁, p₃} ∨
          ({u, v} : Finset α) = {p₂, p₃} ∨ (∃ b ∈ L, ({u, v} : Finset α) = {p₁, b}) := by
        intro u v huv
        have huI : u ∈ I := huv.1
        have hvI : v ∈ I := huv.2.1
        have huv_ne : u ≠ v := huv.ne
        rw [hI_eq] at huI hvI
        simp only [Finset.mem_insert] at huI hvI
        rcases huI with rfl | rfl | rfl | huL <;> rcases hvI with rfl | rfl | rfl | hvL
        · exact (huv_ne rfl).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨v, hvL, rfl⟩))
        · exact Or.inl (Finset.pair_comm _ _)
        · exact (huv_ne rfl).elim
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exfalso
          rcases Finset.mem_insert.mp hvL with rfl | hvR
          · exact hno_02 huv.symm
          · exact hRest_no2 v hvR huv.symm
        · exact Or.inr (Or.inl (Finset.pair_comm _ _))
        · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))
        · exact (huv_ne rfl).elim
        · exfalso
          rcases Finset.mem_insert.mp hvL with rfl | hvR
          · exact hno_03 huv.symm
          · exact hRest_no3 v hvR huv.symm
        · exact Or.inr (Or.inr (Or.inr ⟨u, huL, Finset.pair_comm _ _⟩))
        · exfalso
          rcases Finset.mem_insert.mp huL with rfl | huR
          · exact hno_02 huv
          · exact hRest_no2 u huR huv
        · exfalso
          rcases Finset.mem_insert.mp huL with rfl | huR
          · exact hno_03 huv
          · exact hRest_no3 u huR huv
        · exfalso
          rcases Finset.mem_insert.mp huL with rfl | huR <;> rcases Finset.mem_insert.mp hvL with rfl | hvR
          · exact huv_ne rfl
          · exact hRest_no0 v hvR huv.symm
          · exact hRest_no0 u huR huv
          · exact hRest_noEdge u huR v hvR huv_ne huv
      exact m2_k3Star_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hle2
        hp₁I hp₂I hp₃I hp12 hp13 hp23 hLsub hp1L hp2L hp3L hI_eq hL2
        (h2Adj_s2_nonempty ep12) (h2Adj_s2_nonempty h13') (h2Adj_s2_nonempty ep23) hB_ne hH₂_only
    · -- `Double-Star` with spine `(p₁, p₂)` and leaf sets `L₁` (at `p₁`, `|L₁| ≥ 2`) and `L₂` (at `p₂`, nonempty)!
      let L₁ : Finset α := insert p₀ (Rest.filter (fun u => (h2Graph G I).Adj u p₁))
      let L₂ : Finset α := insert p₃ (Rest.filter (fun u => (h2Graph G I).Adj u p₂))
      have hL₁sub : L₁ ⊆ I := Finset.insert_subset hp₀I ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      have hL₂sub : L₂ ⊆ I := Finset.insert_subset hp₃I ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      have hp1L₁ : p₁ ∉ L₁ := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hp01 h1.symm
        · exact (hRest_ne p₁ (Finset.mem_filter.mp h2).1).2.1 rfl
      have hp2L₁ : p₂ ∉ L₁ := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hp02 h1.symm
        · exact (hRest_ne p₂ (Finset.mem_filter.mp h2).1).2.2.1 rfl
      have hp1L₂ : p₁ ∉ L₂ := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hp13 h1
        · exact (hRest_ne p₁ (Finset.mem_filter.mp h2).1).2.1 rfl
      have hp2L₂ : p₂ ∉ L₂ := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hp23 h1
        · exact (hRest_ne p₂ (Finset.mem_filter.mp h2).1).2.2.1 rfl
      have hL12_disj : Disjoint L₁ L₂ := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_insert.mp hz1 with rfl | hz1F <;> rcases Finset.mem_insert.mp hz2 with h2 | hz2F
        · exact hp03 h2
        · exact (hRest_ne z (Finset.mem_filter.mp hz2F).1).1 rfl
        · exact (hRest_ne z (Finset.mem_filter.mp hz1F).1).2.2.2 h2
        · exact hRest_notBoth z (Finset.mem_filter.mp hz1F).1
            ⟨(Finset.mem_filter.mp hz1F).2, (Finset.mem_filter.mp hz2F).2⟩
      have hI_eq : I = insert p₁ (insert p₂ (L₁ ∪ L₂)) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_union]
        constructor
        · intro hzI
          by_cases h1 : z = p₁
          · exact Or.inl h1
          · by_cases h2 : z = p₂
            · exact Or.inr (Or.inl h2)
            · by_cases h0 : z = p₀
              · exact Or.inr (Or.inr (Or.inl (h0.symm ▸ Finset.mem_insert_self p₀ _)))
              · by_cases h3' : z = p₃
                · exact Or.inr (Or.inr (Or.inr (h3'.symm ▸ Finset.mem_insert_self p₃ _)))
                · have hzR : z ∈ Rest := Finset.mem_sdiff.mpr ⟨hzI, by
                    simp only [P4, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
                  rcases hRest_att z hzR with hz1 | hz2
                  · exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzR, hz1⟩))))
                  · exact Or.inr (Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzR, hz2⟩))))
        · rintro (rfl | rfl | hz1 | hz2)
          · exact hp₁I
          · exact hp₂I
          · exact hL₁sub hz1
          · exact hL₂sub hz2
      have hL₁2 : 2 ≤ L₁.card := by
        have hsub : ({p₀, w₀} : Finset α) ⊆ L₁ := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz0 | hzw
          · subst z; exact Finset.mem_insert_self p₀ _
          · subst z; exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hw₀Rest, ew0⟩)
        exact (by rw [Finset.card_pair hw₀_ne.1.symm] : 2 ≤ ({p₀, w₀} : Finset α).card).trans
          (Finset.card_le_card hsub)
      have hL₂ne : L₂.Nonempty := ⟨p₃, Finset.mem_insert_self p₃ _⟩
      have hS₂L₁_ne : ∀ a ∈ L₁, (s2Set G I p₁ a).Nonempty := fun a ha => by
        rcases Finset.mem_insert.mp ha with rfl | haF
        · exact h2Adj_s2_nonempty ep01.symm
        · exact h2Adj_s2_nonempty (Finset.mem_filter.mp haF).2.symm
      have hS₂L₂_ne : ∀ b ∈ L₂, (s2Set G I p₂ b).Nonempty := fun b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hbF
        · exact h2Adj_s2_nonempty ep23
        · exact h2Adj_s2_nonempty (Finset.mem_filter.mp hbF).2.symm
      have hL₁_no2 : ∀ a ∈ L₁, ¬(h2Graph G I).Adj a p₂ := fun a ha ha2 => by
        rcases Finset.mem_insert.mp ha with rfl | haF
        · exact hno_02 ha2
        · exact hRest_notBoth a (Finset.mem_filter.mp haF).1 ⟨(Finset.mem_filter.mp haF).2, ha2⟩
      have hL₂_no1 : ∀ b ∈ L₂, ¬(h2Graph G I).Adj b p₁ := fun b hb hb1 => by
        rcases Finset.mem_insert.mp hb with rfl | hbF
        · exact h13' hb1.symm
        · exact hRest_notBoth b (Finset.mem_filter.mp hbF).1 ⟨hb1, (Finset.mem_filter.mp hbF).2⟩
      have hL₁_noL₁ : ∀ a ∈ L₁, ∀ a' ∈ L₁, a ≠ a' → ¬(h2Graph G I).Adj a a' := fun a ha a' ha' haa' hadj => by
        rcases Finset.mem_insert.mp ha with rfl | haF <;> rcases Finset.mem_insert.mp ha' with rfl | ha'F
        · exact haa' rfl
        · exact hRest_no0 a' (Finset.mem_filter.mp ha'F).1 hadj.symm
        · exact hRest_no0 a (Finset.mem_filter.mp haF).1 hadj
        · exact hRest_noEdge a (Finset.mem_filter.mp haF).1 a' (Finset.mem_filter.mp ha'F).1 haa' hadj
      have hL₂_noL₂ : ∀ b ∈ L₂, ∀ b' ∈ L₂, b ≠ b' → ¬(h2Graph G I).Adj b b' := fun b hb b' hb' hbb' hadj => by
        rcases Finset.mem_insert.mp hb with rfl | hbF <;> rcases Finset.mem_insert.mp hb' with rfl | hb'F
        · exact hbb' rfl
        · exact hRest_no3 b' (Finset.mem_filter.mp hb'F).1 hadj.symm
        · exact hRest_no3 b (Finset.mem_filter.mp hbF).1 hadj
        · exact hRest_noEdge b (Finset.mem_filter.mp hbF).1 b' (Finset.mem_filter.mp hb'F).1 hbb' hadj
      have hL₁_noL₂ : ∀ a ∈ L₁, ∀ b ∈ L₂, ¬(h2Graph G I).Adj a b := fun a ha b hb hadj => by
        rcases Finset.mem_insert.mp ha with rfl | haF <;> rcases Finset.mem_insert.mp hb with rfl | hbF
        · exact hno_03 hadj
        · exact hRest_no0 b (Finset.mem_filter.mp hbF).1 hadj.symm
        · exact hRest_no3 a (Finset.mem_filter.mp haF).1 hadj
        · exact hRest_noEdge a (Finset.mem_filter.mp haF).1 b (Finset.mem_filter.mp hbF).1
            (fun h => Finset.disjoint_left.mp hL12_disj ha (h.symm ▸ hb)) hadj
      have hH₂_only : ∀ u v : α, (h2Graph G I).Adj u v →
          ({u, v} : Finset α) = {p₁, p₂} ∨
          (∃ a ∈ L₁, ({u, v} : Finset α) = {p₁, a}) ∨
          (∃ b ∈ L₂, ({u, v} : Finset α) = {p₂, b}) := by
        intro u v huv
        have huI : u ∈ I := huv.1
        have hvI : v ∈ I := huv.2.1
        have huv_ne : u ≠ v := huv.ne
        rw [hI_eq] at huI hvI
        simp only [Finset.mem_insert, Finset.mem_union] at huI hvI
        rcases huI with rfl | rfl | huL1 | huL2 <;> rcases hvI with rfl | rfl | hvL1 | hvL2
        · exact (huv_ne rfl).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨v, hvL1, rfl⟩)
        · exact (hL₂_no1 v hvL2 huv.symm).elim
        · exact Or.inl (Finset.pair_comm _ _)
        · exact (huv_ne rfl).elim
        · exact (hL₁_no2 v hvL1 huv.symm).elim
        · exact Or.inr (Or.inr ⟨v, hvL2, rfl⟩)
        · exact Or.inr (Or.inl ⟨u, huL1, Finset.pair_comm _ _⟩)
        · exact (hL₁_no2 u huL1 huv).elim
        · exact (hL₁_noL₁ u huL1 v hvL1 huv_ne huv).elim
        · exact (hL₁_noL₂ u huL1 v hvL2 huv).elim
        · exact (hL₂_no1 u huL2 huv).elim
        · exact Or.inr (Or.inr ⟨u, huL2, Finset.pair_comm _ _⟩)
        · exact (hL₁_noL₂ v hvL1 u huL2 huv.symm).elim
        · exact (hL₂_noL₂ u huL2 v hvL2 huv_ne huv).elim
      exact m2_doubleStar_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hle2
        hp₁I hp₂I hp12 hL₁sub hL₂sub hp1L₁ hp2L₁ hp1L₂ hp2L₂ hL12_disj hI_eq hL₁2 hL₂ne
        (h2Adj_s2_nonempty ep12) hS₂L₁_ne hS₂L₂_ne hH₂_only
  -- Now pick `w₀ ∈ I \ {v₀, v₁, v₂, v₃}` (exists since `5 ≤ I.card`) and orient `(v₀, v₁, v₂, v₃)`!
  have hall_deg := m2_no_Iout_of_P4 hconn ht5 hIind hImax hle2 h01 h02 h03 h12 h13 h23 e01 e12 e23
  have hex_w0 : (I \ ({v₀, v₁, v₂, v₃} : Finset α)).Nonempty := by
    apply Finset.card_pos.mp
    have hcard4 : ({v₀, v₁, v₂, v₃} : Finset α).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
    have := Finset.card_sdiff_add_card_inter I ({v₀, v₁, v₂, v₃} : Finset α)
    have hinter : (I ∩ ({v₀, v₁, v₂, v₃} : Finset α)).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hcard4
    omega
  obtain ⟨w₀, hw₀⟩ := hex_w0
  have hw₀I : w₀ ∈ I := (Finset.mem_sdiff.mp hw₀).1
  have hw₀_notP4 : w₀ ∉ ({v₀, v₁, v₂, v₃} : Finset α) := (Finset.mem_sdiff.mp hw₀).2
  rcases m2_p4_vertex_attach hconn ht5 hIind hImax hle2 h01 h02 h03 h12 h13 h23
      e01 e12 e23 (hall_deg w₀ hw₀I) with hP4 | ⟨_, hw0v1 | hw0v2⟩
  · exact (hw₀_notP4 hP4).elim
  · exact horiented h01 h02 h03 h12 h13 h23 e01 e12 e23 hw₀I hw₀_notP4 hw0v1
  · have hw₀_notRev : w₀ ∉ ({v₃, v₂, v₁, v₀} : Finset α) := fun h => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h hw₀_notP4
      exact hw₀_notP4 (by tauto)
    exact horiented h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm
      e23.symm e12.symm e01.symm hw₀I hw₀_notRev hw0v2

/-- When all edges of `H₂` are incident to a single star center `a₀ ∈ I`, route to:
- `k3_twoPureS1_reduction` if `|I_out| ≥ 2`,
- `m2_twoCluster_star_hasHamiltonianPath` if `k3_twoCluster_crossBlock` uses both colors,
- `m2_oneCluster_star_hasHamiltonianPath` if `k3_twoCluster_crossBlock` is monochromatic. -/
private lemma m2_star_hasHamiltonianPath {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h3 : 3 ≤ vertexConnectivity G) (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) → HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI5 : 5 ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    {a₀ : α} (ha₀I : a₀ ∈ I)
    (hstar : ∀ u v : α, (h2Graph G I).Adj u v → u = a₀ ∨ v = a₀) :
    HasHamiltonianPath G := by
  classical
  let L_star : Finset α := (I.erase a₀).filter (fun b => (h2Graph G I).Adj a₀ b)
  let Iout : Finset α := (I.erase a₀) \ L_star
  have hLsub : L_star ⊆ I.erase a₀ := Finset.filter_subset _ _
  have hB_ne : ∀ b ∈ L_star, (s2Set G I a₀ b).Nonempty := fun b hb =>
    h2Adj_s2_nonempty (Finset.mem_filter.mp hb).2
  have hH₂_star : ∀ u v : α, (h2Graph G I).Adj u v → ∃ b ∈ L_star, ({u, v} : Finset α) = {a₀, b} := by
    intro u v huv
    rcases hstar u v huv with rfl | rfl
    · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv.ne.symm, huv.2.1⟩, huv⟩, rfl⟩
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv.ne, huv.1⟩, huv.symm⟩, Finset.pair_comm _ _⟩
  by_cases hIout2 : 2 ≤ Iout.card
  · obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < Iout.card)
    have hno_h2 : ∀ c ∈ Iout, ∀ w : α, ¬(h2Graph G I).Adj c w := fun c hc w hcw => by
      rcases hstar c w hcw with rfl | rfl
      · exact Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hc).1 rfl
      · exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hc).1, hcw.symm⟩)
    have hc₁I := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hc₁).1
    have hc₂I := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hc₂).1
    exact k3_twoPureS1_reduction G h3 ht5 hmin I hIind hImax (by omega) hc₁I hc₂I hc12
      (pureS1_of_no_h2_adj ht5 hIind hImax hle2 hc₁I (hno_h2 c₁ hc₁))
      (pureS1_of_no_h2_adj ht5 hIind hImax hle2 hc₂I (hno_h2 c₂ hc₂))
  · have hIout_le1 : ((I.erase a₀) \ L_star).card ≤ 1 := by dsimp only [Iout] at hIout2; omega
    have hL3 : 3 ≤ L_star.card := by
      have hsum := Finset.card_sdiff_add_card_eq_card hLsub
      have her := Finset.card_erase_of_mem ha₀I
      omega
    obtain ⟨col, hcol⟩ := k3_twoCluster_crossBlock G ht5 I hIind a₀ ha₀I L_star hLsub hL3 (s2Set G I a₀)
      hB_ne (fun _ _ _ hx => (mem_s2Set.mp hx).1) (fun _ _ _ hx => s2_adj_left hx)
      (fun _ _ _ hx => s2_adj_right hx)
      (fun _ _ _ hx b' hb' hb'b =>
        s2_not_adj_I hx (Finset.mem_of_mem_erase (hLsub hb')) (Finset.ne_of_mem_erase (hLsub hb')) hb'b)
    by_cases hC1 : ∃ b ∈ L_star, ∃ x ∈ s2Set G I a₀ b, col x = true
    · by_cases hC2 : ∃ b ∈ L_star, ∃ x ∈ s2Set G I a₀ b, col x = false
      · exact m2_twoCluster_star_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hI5 hle2
          ha₀I hLsub hL3 hIout_le1 hB_ne hH₂_star hcol hC1 hC2
      · push Not at hC2
        have hall_true : ∀ b ∈ L_star, ∀ x ∈ s2Set G I a₀ b, col x = true := fun b hb x hx => by
          have hne := hC2 b hb x hx
          revert hne; cases col x <;> simp
        exact m2_oneCluster_star_hasHamiltonianPath G h3 ht5 I hIind hImax hle2
          ha₀I hLsub hL3 hIout_le1 hB_ne hH₂_star (fun i hi j hj hij x hx y hy =>
            (hcol i hi j hj hij x hx y hy).mpr ((hall_true i hi x hx).trans (hall_true j hj y hy).symm))
    · push Not at hC1
      have hall_false : ∀ b ∈ L_star, ∀ x ∈ s2Set G I a₀ b, col x = false := fun b hb x hx => by
        have hne := hC1 b hb x hx
        revert hne; cases col x <;> simp
      exact m2_oneCluster_star_hasHamiltonianPath G h3 ht5 I hIind hImax hle2
        ha₀I hLsub hL3 hIout_le1 hB_ne hH₂_star (fun i hi j hj hij x hx y hy =>
          (hcol i hi j hj hij x hx y hy).mpr ((hall_false i hi x hx).trans (hall_false j hj y hy).symm))

/-- **Module 1 Headline Theorem (`m = 2` Regime Closure)**:
Every `3`-connected finite simple graph `G` with `largestInducedTreeSize G ≤ 5` (assuming all
smaller `3`-connected induced subgraphs have a Hamiltonian path) that has a maximum independent set
`I` of size `|I| ≥ 5` with `max_{x ∉ I} |N(x) ∩ I| = 2` has a Hamiltonian path. -/
theorem k3_m2_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) →
      HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI5 : 5 ≤ I.card)
    (hle2 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 2)
    (hex2 : ∃ x : α, x ∉ I ∧ (indepNbhd G I x).card = 2) :
    HasHamiltonianPath G := by
  classical
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  by_cases h2m : ∃ a₁ b₁ a₂ b₂ : α,
      (h2Graph G I).Adj a₁ b₁ ∧ (h2Graph G I).Adj a₂ b₂ ∧
      a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂
  · -- Case M2-I (`ν(H₂) ≥ 2`): two disjoint `H₂`-edges yield a `P₄` → `K₃ + Star` or `Double-Star`.
    obtain ⟨a₁, b₁, a₂, b₂, e₁, e₂, ha1a2, ha1b2, hb1a2, hb1b2⟩ := h2m
    obtain ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, e01, e12, e23⟩ :=
      m2_exists_P4_of_twoMatching hconn ht5 hIind hImax hle2 e₁ e₂ ha1a2 ha1b2 hb1a2 hb1b2
    exact m2_p4_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hI5 hle2
      h01 h02 h03 h12 h13 h23 e01 e12 e23
  · -- Case M2-II (`ν(H₂) = 1`): `H₂` is either a Star or a `K₃` (plus `|I_out| ≥ 2` pure `S₁`-leaves).
    have hhit : ∀ {a b u v : α}, (h2Graph G I).Adj a b → (h2Graph G I).Adj u v →
        u = a ∨ u = b ∨ v = a ∨ v = b := by
      intro a b u v hab huv
      by_contra hnot
      push Not at hnot
      exact h2m ⟨a, b, u, v, hab, huv, hnot.1.symm, hnot.2.2.1.symm, hnot.2.1.symm, hnot.2.2.2.symm⟩
    obtain ⟨x₀, hx₀I, hx₀2⟩ := hex2
    obtain ⟨a₀, b₀, hab₀, hMeq⟩ := exists_pair_of_card_eq_two hx₀2
    have ha₀I : a₀ ∈ I := (mem_indepNbhd.mp (hMeq.symm ▸ Finset.mem_insert_self a₀ {b₀})).1
    have hb₀I : b₀ ∈ I := (mem_indepNbhd.mp (hMeq.symm ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀))).1
    have eab₀ : (h2Graph G I).Adj a₀ b₀ := ⟨ha₀I, hb₀I, hab₀, x₀, hx₀I, hMeq⟩
    by_cases hstar_a : ∀ u v : α, (h2Graph G I).Adj u v → u = a₀ ∨ v = a₀
    · exact m2_star_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hI5 hle2 ha₀I hstar_a
    · push Not at hstar_a
      obtain ⟨u₁, v₁, huv₁, hu1a, hv1a⟩ := hstar_a
      have hex_c₀ : ∃ c₀ : α, c₀ ≠ a₀ ∧ c₀ ≠ b₀ ∧ (h2Graph G I).Adj b₀ c₀ := by
        rcases hhit eab₀ huv₁ with rfl | rfl | rfl | rfl
        · exact (hu1a rfl).elim
        · exact ⟨v₁, hv1a, huv₁.ne.symm, huv₁⟩
        · exact (hv1a rfl).elim
        · exact ⟨u₁, hu1a, huv₁.ne, huv₁.symm⟩
      obtain ⟨c₀, hca₀, hcb₀, ebc₀⟩ := hex_c₀
      by_cases hstar_b : ∀ u v : α, (h2Graph G I).Adj u v → u = b₀ ∨ v = b₀
      · exact m2_star_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hI5 hle2 hb₀I hstar_b
      · push Not at hstar_b
        obtain ⟨u₂, v₂, huv₂, hu2b, hv2b⟩ := hstar_b
        have eac₀ : (h2Graph G I).Adj a₀ c₀ := by
          rcases hhit eab₀ huv₂ with rfl | rfl | rfl | rfl
          · rcases hhit ebc₀ huv₂ with h | h | h | h
            · exact (hab₀ h).elim
            · exact (hca₀ h.symm).elim
            · exact (hv2b h).elim
            · exact h ▸ huv₂
          · exact (hu2b rfl).elim
          · rcases hhit ebc₀ huv₂ with h | h | h | h
            · exact (hu2b h).elim
            · exact (h ▸ huv₂).symm
            · exact (hab₀ h).elim
            · exact (hca₀ h.symm).elim
          · exact (hv2b rfl).elim
        -- Every `H₂`-edge lies inside `{a₀, b₀, c₀}`, so `I \ {a₀, b₀, c₀}` has `≥ 2` pure `S₁`-leaves!
        let Rem : Finset α := I \ ({a₀, b₀, c₀} : Finset α)
        have hRem_noH2 : ∀ d ∈ Rem, ∀ w : α, ¬(h2Graph G I).Adj d w := by
          intro d hd w hdw
          have hd_not := (Finset.mem_sdiff.mp hd).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd_not
          push Not at hd_not
          rcases hhit eab₀ hdw with rfl | rfl | rfl | rfl
          · exact hd_not.1 rfl
          · exact hd_not.2.1 rfl
          · rcases hhit ebc₀ hdw with rfl | rfl | h | h
            · exact hd_not.2.1 rfl
            · exact hd_not.2.2 rfl
            · exact hab₀ h
            · exact hca₀ h.symm
          · rcases hhit eac₀ hdw with rfl | rfl | h | h
            · exact hd_not.1 rfl
            · exact hd_not.2.2 rfl
            · exact hab₀ h.symm
            · exact hcb₀ h.symm
        have hRem2 : 2 ≤ Rem.card := by
          have htri : ({a₀, b₀, c₀} : Finset α).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
          have := Finset.card_sdiff_add_card_inter I ({a₀, b₀, c₀} : Finset α)
          have hinter : (I ∩ ({a₀, b₀, c₀} : Finset α)).card ≤ 3 :=
            (Finset.card_le_card Finset.inter_subset_right).trans htri
          dsimp only [Rem]; omega
        obtain ⟨d₁, hd₁, d₂, hd₂, hd12⟩ := Finset.one_lt_card.mp (by omega : 1 < Rem.card)
        have hd₁I := (Finset.mem_sdiff.mp hd₁).1
        have hd₂I := (Finset.mem_sdiff.mp hd₂).1
        exact k3_twoPureS1_reduction G h3 ht5 hmin I hIind hImax (by omega) hd₁I hd₂I hd12
          (pureS1_of_no_h2_adj ht5 hIind hImax hle2 hd₁I (hRem_noH2 d₁ hd₁))
          (pureS1_of_no_h2_adj ht5 hIind hImax hle2 hd₂I (hRem_noH2 d₂ hd₂))

end WOW199
