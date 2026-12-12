/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EqualityPatterns
public import WOW199.CutIncidence

/-!
# An equality cut has size at most twice the connectivity

For k ≥ 4 the original induced-tree hypothesis forces c(G−S) < |S|
whenever |S| > 2k. No restriction on adjacency inside S is used.
-/

@[expose] public section

namespace WOW199
open Finset TightCut TightCut.Large SimpleGraph
open scoped Classical

namespace Equality.Rows

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
variable {M : X → Finset Y} {k r : ℕ} (h : Rows M k r)

include h

private lemma short_block (hr : 1 ≤ r) {x y : X} (hy : Extreme M k y)
    (hx : x ∈ big M k) (hxy : Disjoint (M x) (M y))
    (U : Finset Y) (hu : 3 ≤ U.card) (hsmall : U.card ≤ k)
    (hu₁ : ∀ u, k ≤ (M u).card → Disjoint (M u) (M y) → U ⊆ M u)
    (hu₂ : ∀ u ∈ big M k, ¬ Disjoint (M u) (M y) → M u \ M y ⊆ U) : False := by
  have hk := h.hk
  have hs := hy.size
  obtain ⟨c,hcx,hc⟩ := exists_mem_notMem_of_card_lt_card
    (show U.card < (M x).card by rw [in_big.mp hx]; omega)
  have hpt : ∀ v, U.card*((if c ∈ M v then k-1 else 0) + (M y ∩ M v).card) ≤
      (k-1)*(U ∩ M v).card + (if v ∈ low M k then U.card*(k-1) else 0) := by
    intro v
    by_cases hd : Disjoint (M v) (M y)
    · rw [disjoint_iff_inter_eq_empty.mp hd.symm, card_empty, add_zero]
      by_cases hv : k ≤ (M v).card
      · rw [inter_eq_left.mpr (hu₁ v hv hd),mul_comm (k-1)]
        split_ifs <;> simp
      · rw [ite_eq_left (show v ∈ low M k from mem_filter.mpr ⟨mem_univ _,by omega⟩)]
        split <;> simp
    have hcv : c ∉ M v := by
      intro hc'
      have hfull : v ∈ big M k := by
        have hb := h.bridge x hx y v hxy (not_disjoint_iff.mpr ⟨c,hcx,hc'⟩)
          (fun hg => hd hg.symm)
        have := h.upper v
        exact in_big.mpr (by omega)
      exact hc (hu₂ _ hfull hd (mem_sdiff.mpr ⟨hc',disjoint_left.mp hxy hcx⟩))
    rw [ite_eq_right hcv, zero_add]
    by_cases hv : k ≤ (M v).card
    · have hv' := h.cross_full hy hv hd
      have hle : (M v \ M y).card ≤ (U ∩ M v).card :=
        card_le_card (subset_inter (hu₂ _ hv' hd) sdiff_subset)
      obtain ⟨h₁,h₂⟩ := h.split_row hy hv' hd
      rw [inter_comm (M v) (M y)] at h₁
      apply le_add_right
      have h₃ : k-1+1 = k := by omega
      linarith only [Nat.mul_le_mul_left (k-1) hle, congrArg (U.card * ·) h₁,
        congrArg ((k-1) * ·) h₂, Nat.mul_le_mul_right k hsmall,
        congrArg (· * k) h₃,h₃,hk]
    · rw [ite_eq_left (show v ∈ low M k from mem_filter.mpr ⟨mem_univ _,by omega⟩)]
      have he := card_le_card (show M y ∩ M v ⊆ M y from inter_subset_left)
      exact le_add_left (Nat.mul_le_mul_left _ (by omega))
  have ht := sum_le_sum (s := univ) fun v _ => hpt v
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    ← mul_sum] at ht
  have h₁ := h.lower_cols (M y)
  rw [show (M y).card = k-1 by omega] at h₁
  have h₂ := Nat.mul_le_mul_right (k-1) (h.lower c)
  have hl : U.card*k ≤ U.card*(low M k).card + E M k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k-1 by omega)
    linarith only [ht, Nat.mul_le_mul_left U.card h₁, Nat.mul_le_mul_left U.card h₂,
      Nat.mul_le_mul_left (k-1) (h.upper_cols U)]
  have hh := h.scarce hr hy
  have hlow : (low M k).card ≤ k := by omega
  linarith only [hl,hh,Nat.mul_le_mul_right k hu,
    Nat.mul_le_mul_left (U.card-3) hlow,congrArg (· * k) (Nat.sub_add_cancel hu),
    congrArg (· * (low M k).card) (Nat.sub_add_cancel hu)]

theorem impossible (hr : 1 ≤ r) : False := by
  obtain ⟨y,hy₁,hy₂⟩ := h.extreme hr
  have hy : Extreme M k y := ⟨hy₁,hy₂⟩
  obtain ⟨x,hx,hxy⟩ := in_bad.mp hy₁
  let A := (big M k).filter fun u => ¬ Disjoint (M u) (M y)
  let U := A.biUnion fun u => M u \ M y
  have hu₂ : ∀ u ∈ big M k, ¬ Disjoint (M u) (M y) → M u \ M y ⊆ U :=
    fun u hu hd c hc => mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,hd⟩,hc⟩
  have hu₁ : ∀ u, k ≤ (M u).card → Disjoint (M u) (M y) → U ⊆ M u := by
    intro u hu hd c hc
    obtain ⟨a,ha,hca⟩ := mem_biUnion.mp hc
    exact h.contains hy (mem_filter.mp ha).1 (mem_filter.mp ha).2 hu hd hca
  have hx' := in_big.mp hx
  have hsub : U ⊆ M x := hu₁ x (by omega) hxy
  obtain ⟨z,hz,hzy⟩ := h.met hy
  have hu : 3 ≤ U.card := by
    have := (h.split_row hy hz hzy).2
    have := card_le_card (hu₂ z hz hzy)
    have := h.hk
    omega
  by_cases hs : U.card ≤ k
  · exact h.short_block hr hy hx hxy U hu hs hu₁ hu₂
  have he : U = M x := eq_of_subset_of_card_le hsub (by omega)
  have hlt : (M x ∪ M y).card < (univ : Finset Y).card := by
    rw [card_union_of_disjoint hxy, card_univ, h.cols]
    omega
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hlow : (univ.filter fun u => c ∈ M u) ⊆ low M k := by
    intro u hu'
    have hcu := (mem_filter.mp hu').2
    refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun ha => hc ?_⟩
    by_cases hd : Disjoint (M u) (M y)
    · have hxu := hu₁ u ha hd
      rw [he] at hxu
      have heq := eq_of_subset_of_card_le hxu ((h.upper u).trans_eq hx'.symm)
      exact mem_union_left _ (heq.symm ▸ hcu)
    · have hc' : c ∈ M u \ M y := mem_sdiff.mpr ⟨hcu, fun hg => hc (mem_union_right _ hg)⟩
      exact mem_union_left _ (hsub (hu₂ u (h.cross_full hy ha hd) hd hc'))
  have := (h.lower c).trans (card_le_card hlow)
  have := h.scarce hr hy
  omega

end Equality.Rows


variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Translate the graph bounds to a family of rows. This includes the boundary
at precisely twice the connectivity. -/
lemma Equality.rows_of_cut (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (S : Finset α)
    (he : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card)
    [Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent]
    {r : ℕ} (hr : S.card = 2*vertexConnectivity G+r) :
    Rows (fun x : ↥S => compNbhd G S x.1) (vertexConnectivity G) r := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  set k := vertexConnectivity G
  have hs : 2*k ≤ S.card := by omega
  have ht : largestInducedTreeSize G ≤ k+2 := by omega
  have hsep : 2 ≤ Nat.card H.ConnectedComponent := by rw [he]; omega
  have hu : ∀ x ∈ S, (compNbhd G S x).card ≤ k+1 :=
    fun x hx => by have := nonClique_component_nbhd_bound G hκ S x hx; omega
  obtain ⟨hp,_,hd⟩ := componentNeighborhood_bounds_with_bridge G hconn
    (by omega : 1 ≤ k) ht S hu
  let M := fun x : ↥S => compNbhd G S x.1
  have hf : (big M k).Nonempty := by
    by_contra! hn
    have hle : ∀ x ∈ S, (compNbhd G S x).card ≤ k := by
      intro x hx
      have hlt := hu x hx
      by_contra! hg
      have : (⟨x,hx⟩ : ↥S) ∈ big M k := in_big.mpr (by change (compNbhd G S x).card = _; omega)
      simp [hn] at this
    have hb := wow199_component_bound_of_no_full_row G hconn hκ (by omega) S hle
    dsimp only at hb
    rw [he] at hb
    change k*S.card+1 ≤ (k-1)*S.card+2*k at hb
    have heq : k-1+1 = k := by omega
    linarith only [hs, hb, congrArg (· * S.card) heq]
  have hne : ∀ x ∈ big M k, ∀ y, Disjoint (M x) (M y) → x.1 ≠ y.1 := by
    intro x hx y hdis h
    obtain rfl := Subtype.ext h
    have := in_big.mp hx
    have heq : M x = ∅ := disjoint_self.mp hdis
    rw [heq,card_empty] at this
    omega
  change Equality.Rows M k r
  refine ⟨hk,by rw [Fintype.card_coe, hr], ?_, tight_column_degree G S hsep,
    fun x => hu x.1 x.2, hf, ?_, ?_, ?_, ?_⟩
  · change Fintype.card H.ConnectedComponent = _
    rw [← Nat.card_eq_fintype_card,he,hr]
  · intro x hx y hdis
    have hb : (M x).card + (M y).card ≤ k-1+(k+1) :=
      (hd _ x.2 _ y.2 (hne x hx y hdis) hdis).1
    have := in_big.mp hx
    omega
  · intro x hx y hi
    by_cases h : x = y
    · subst y; rw [inter_self, in_big.mp hx]; omega
    have hh : (M x \ M y).card + (M y \ M x).card ≤ k :=
      hp _ x.2 _ y.2 (fun he => h (Subtype.ext he))
        (.inr ((not_disjoint_iff.mp hi).imp fun _ => mem_inter.mpr))
    have := card_sdiff_add_card_inter (M x) (M y)
    have h₂ := card_sdiff_add_card_inter (M y) (M x)
    rw [inter_comm] at h₂
    have := in_big.mp hx
    omega
  · intro x hx y v hdis hxv hyv
    have hh := in_big.mp hx
    refine tightCut_bridge ht x.2 y.2 v.2 hh hdis ?_ hxv hyv
    intro ha
    have hdif := hp _ x.2 _ y.2 ha.ne (.inl ha)
    rw [sdiff_eq_self_of_disjoint hdis, sdiff_eq_self_of_disjoint hdis.symm] at hdif
    omega
  · intro x hx y hdis hh
    have hx' := in_big.mp hx
    obtain ⟨z,hz,hz',hzy⟩ := (hd _ x.2 _ y.2 (hne x hx y hdis) hdis).2 rfl hx' hh
    exact ⟨⟨z,hz⟩,in_big.mpr hz',hzy⟩

/-- Every equality cut has at most twice the connectivity many vertices.
There is no hypothesis of nontraceability or of independence on either side. -/
theorem wow199_equality_cut_size (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (S : Finset α)
    (he : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card) :
    S.card ≤ 2*vertexConnectivity G := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  set k := vertexConnectivity G
  by_contra! hs
  let r := S.card - 2*k
  have hr : S.card = 2*k+r := by unfold r; omega
  exact (Equality.rows_of_cut G hconn hκ hk S he hr).impossible (by omega)

/-- Strict component inequality on the entire range |S| > 2κ. -/
theorem wow199_large_cut_strict (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (S : Finset α) (hs : 2*vertexConnectivity G < S.card) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent < S.card := by
  have := (universal_toughness G hconn hκ S).1
  by_contra! hn
  rcases hn.eq_or_lt with he|hl
  · exact hs.not_ge (wow199_equality_cut_size G hconn hκ hk S he.symm)
  · exact hs.not_ge (scattering_one_cut_lt_two_kappa G hconn hκ S
      (card_pos.mp (by omega)) (by omega)).le

end WOW199
