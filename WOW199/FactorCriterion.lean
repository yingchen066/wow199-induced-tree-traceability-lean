/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ToughBudget

/-!
# The inequalities in Tutte's 2-factor theorem

Take disjoint sets A and T. Write S = V ∖ T and U = S ∖ A and label
the components of G[U] by f. For a 1-tough WOW graph with κ ≥ 4 we prove
|T| ≤ |A| + e(T) + ∑ C, ⌊e(C,T)/2⌋. The classical equivalence of these
inequalities with existence of a 2-factor is separate from this file.
-/

@[expose] public section

namespace WOW199
open SimpleGraph Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private lemma order_edge_components (G : SimpleGraph α) :
    Nat.card α ≤ G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  classical
  let : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [← G.sum_connectedComponent_ncard_supp,← G.sum_connectedComponent_ncard_edgeSet,
    ← Fintype.card_eq_nat_card,Fintype.card_eq_sum_ones,← sum_add_distrib]
  exact sum_le_sum fun c _ => c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one

variable [Nontrivial α]

private lemma two_edges_out (G : SimpleGraph α)
    (hk : 2 ≤ vertexConnectivity G) (D : Finset α) (hne : D.Nonempty)
    (hproper : ∃ y, y ∉ D) :
    open scoped Classical in
    2 ≤ ∑ u ∈ D, ((univ \ D).filter (G.Adj u)).card := by
  classical
  let N (u : α) := (univ \ D).filter (G.Adj u)
  have hex (R : Finset α) (hr : R.card < vertexConnectivity G) (v : α) (hv : v ∈ D)
      (hv' : v ∉ R) (z : α) (hz : z ∉ D) (hz' : z ∉ R) :
      ∃ u ∈ D, u ∉ R ∧ ∃ w ∈ N u, w ∉ R := by
    by_contra! hno
    obtain ⟨p⟩ := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) hr
      ⟨v,hv'⟩ ⟨z,hz'⟩
    have stay : ∀ {a b : ↥((R : Set α)ᶜ)}, (G.induce ((R : Set α)ᶜ)).Walk a b →
        a.1 ∈ D → b.1 ∈ D := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha
        apply ih
        by_contra hn
        exact b.2 (hno a.1 ha a.2 b.1
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,hab⟩))
    exact hz (stay p hv)
  obtain ⟨v,hv⟩ := hne
  obtain ⟨z,hz⟩ := hproper
  obtain ⟨x,hx,_,y,hy,_⟩ := hex ∅ (by simp; omega) v hv (by simp) z hz (by simp)
  have hxy := card_pos.mpr (show (N x).Nonempty from ⟨y,hy⟩)
  have hy' := (mem_sdiff.mp (mem_filter.mp hy).1).2
  change 2 ≤ ∑ u ∈ D, (N u).card
  by_cases h : 1 < D.card
  · obtain ⟨a,ha⟩ := card_pos.mp (by rw [card_erase_of_mem hx]; omega : 0 < (D.erase x).card)
    obtain ⟨w,hw,hne',t,ht,_⟩ := hex {x} (by rw [card_singleton]; omega) a
      (mem_of_mem_erase ha) (by simpa using ne_of_mem_erase ha) y hy' (by
        intro hmem
        exact hy' ((mem_singleton.mp hmem).symm ▸ hx))
    have h1 := card_pos.mpr (show (N w).Nonempty from ⟨t,ht⟩)
    rw [← add_sum_erase _ _ hx]
    have := single_le_sum (f := fun u => (N u).card) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨show w ≠ x by simpa using hne',hw⟩)
    omega
  · have hc := vertexConnectivity_le_card_sub_one G
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((univ \ D).erase y).card by
      rw [card_erase_of_mem (mem_filter.mp hy).1,card_sdiff_of_subset (subset_univ _),card_univ]
      omega)
    obtain ⟨w,hw,_,t,ht,ht'⟩ := hex {y} (by rw [card_singleton]; omega)
      x hx (by simp [show x ≠ y from fun he => hy' (he ▸ hx)])
      a (mem_sdiff.mp (mem_of_mem_erase ha)).2 (by simpa using ne_of_mem_erase ha)
    have hwx := card_le_one_iff.mp (le_of_not_gt h) hw hx
    subst w
    exact (show 1 < (N x).card from one_lt_card.mpr ⟨t,ht,y,hy,by simpa using ht'⟩).trans_le
      (single_le_sum (f := fun u => (N u).card) (fun _ _ => Nat.zero_le _) hx)

private lemma order_le_edges (G : SimpleGraph α)
    (hk : 2 ≤ vertexConnectivity G) : Fintype.card α ≤ G.edgeSet.ncard := by
  classical
  have hl : ∀ u ∈ univ, 2 ≤ G.degree u := by
    intro u _
    obtain ⟨y,hy⟩ := exists_ne u
    have h := two_edges_out G hk {u} (singleton_nonempty _) ⟨y,by simpa using hy⟩
    rw [sum_singleton] at h
    rw [degree,neighborFinset_eq_filter]
    exact h.trans (card_le_card (filter_subset_filter _ sdiff_subset))
  have h := sum_le_sum hl
  rw [sum_const,smul_eq_mul,card_univ,sum_degrees_eq_twice_card_edges,edgeFinset_card] at h
  change _ ≤ Nat.card G.edgeSet
  rw [Nat.card_eq_fintype_card]
  omega

omit [Nontrivial α] in
private lemma incidence_le_edges (G : SimpleGraph α) (S : Finset α) (v : α) :
    open scoped Classical in
    (compNbhd G S v).card ≤ ((univ \ S).filter (G.Adj v)).card := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let T := (univ \ S).filter (G.Adj v)
  let f := fun u : ↥T => H.connectedComponentMk ⟨u.1,(mem_sdiff.mp (mem_filter.mp u.2).1).2⟩
  have hs : compNbhd G S v ⊆ univ.image f := by
    intro c hc
    obtain ⟨u,hu,hvu⟩ := mem_compNbhd.mp hc
    exact mem_image.mpr ⟨⟨u.1,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,u.2⟩,hvu⟩⟩,mem_univ _,hu⟩
  simpa [T] using (card_le_card hs).trans card_image_le

private lemma labeled_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G)
    (ht : ∀ R : Finset α, R.Nonempty →
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent ≤ R.card)
    (S U : Finset α) (hu : U ⊆ S) (f : α → ι)
    (hf : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u = f v)
    (hc : ∀ i, (U.filter fun v => f v = i).Nonempty →
      (G.induce ((U.filter fun v => f v = i) : Set α)).Connected) :
    open scoped Classical in
    (univ \ S).card ≤ (G.induce ((S : Set α)ᶜ)).edgeSet.ncard + (S \ U).card +
      ∑ i, (∑ v ∈ U with f v = i, ((univ \ S).filter (G.Adj v)).card) / 2 := by
  classical
  let T := univ \ S
  let H := G.induce ((S : Set α)ᶜ)
  let D (i) := U.filter fun v => f v = i
  let e (i) := ∑ v ∈ D i, (T.filter (G.Adj v)).card
  by_cases hte : T = ∅
  · change T.card ≤ _
    rw [hte,card_empty]
    exact Nat.zero_le _
  by_cases hs : S = ∅
  · rw [hs,coe_empty,Set.compl_empty,sdiff_empty,card_univ]
    have hl : (G.induce Set.univ).edgeSet.ncard = G.edgeSet.ncard :=
      Nat.card_congr G.induceUnivIso.mapEdgeSet
    rw [hl]
    exact le_trans (order_le_edges G (by omega)) (by omega)
  have hpos : 1 ≤ (S \ U).card + ∑ i, e i / 2 := by
    by_cases h : S ⊆ U
    swap
    · have hne : (S \ U).Nonempty := sdiff_nonempty.mpr h
      exact (card_pos.mpr hne).trans_le (Nat.le_add_right _ _)
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hs
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hte
    have hle : 2 ≤ e (f x) := by
      have hl := two_edges_out G (by omega) (D (f x)) ⟨x,mem_filter.mpr ⟨h hx,rfl⟩⟩
        ⟨y,fun hmem => (mem_sdiff.mp hy).2 (hu (mem_filter.mp hmem).1)⟩
      apply hl.trans
      apply sum_le_sum
      intro u hmu
      apply card_le_card
      intro v hv
      have huv := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hvs => ?_⟩,huv⟩
      have h1 := mem_filter.mp hmu
      exact (mem_sdiff.mp (mem_filter.mp hv).1).2 (mem_filter.mpr
        ⟨h hvs,(hf u h1.1 v (h hvs) huv).symm.trans h1.2⟩)
    have hl := single_le_sum (f := fun i => e i / 2) (fun _ _ => Nat.zero_le _) (mem_univ (f x))
    omega
  have hsum : (∑ i, (∑ v ∈ U with f v = i, (compNbhd G S v).card) / 2) ≤ ∑ i, e i / 2 := by
    exact sum_le_sum fun i _ => Nat.div_le_div_right
      (sum_le_sum fun v _ => incidence_le_edges G S v)
  have hcomp : Nat.card H.ConnectedComponent ≤ (S \ U).card + ∑ i, e i / 2 :=
    (one_tough_grouped_component_bound G hconn hκ hk ht S U hu f hf hc).trans
      (max_le hpos (Nat.add_le_add_left hsum _))
  have hct : T.card = Nat.card ↥((S : Set α)ᶜ) := by
    change T.card = ((S : Set α)ᶜ).ncard
    rw [Set.ncard_compl,Set.ncard_coe_finset,Nat.card_eq_fintype_card]
    exact by rw [show T = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
  change T.card ≤ H.edgeSet.ncard + (S \ U).card + ∑ i, e i / 2
  rw [hct,add_assoc]
  exact (order_edge_components H).trans (Nat.add_le_add_left hcomp _)

omit [Nontrivial α] in
/-- Tutte's inequalities, with S = V ∖ T and U = S ∖ A. An edge between
a component of G[U] and T contributes exactly once to the inner sum. -/
def SatisfiesTwoFactorCriterion (G : SimpleGraph α) : Prop :=
  open scoped Classical in
  ∀ S U : Finset α, U ⊆ S →
    let H := G.induce (U : Set α)
    letI : Fintype H.ConnectedComponent := Fintype.ofFinite _
    (univ \ S).card ≤ (G.induce ((S : Set α)ᶜ)).edgeSet.ncard + (S \ U).card +
      ∑ c : H.ConnectedComponent, (∑ v ∈ U with
        (∃ hv : v ∈ U, H.connectedComponentMk ⟨v,hv⟩ = c),
        ((univ \ S).filter (G.Adj v)).card) / 2

theorem wow199_one_tough_two_factor_criterion (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G)
    (ht : ∀ R : Finset α, R.Nonempty →
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent ≤ R.card) :
    SatisfiesTwoFactorCriterion G := by
  classical
  intro S U hu H
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let f : α → Option H.ConnectedComponent := fun v =>
    if hv : v ∈ U then some (H.connectedComponentMk ⟨v,hv⟩) else none
  let D (c : H.ConnectedComponent) := U.filter fun v =>
    ∃ hv : v ∈ U, H.connectedComponentMk ⟨v,hv⟩ = c
  have hd (c) : (U.filter fun v => f v = some c) = D c := by
    ext v
    by_cases hv : v ∈ U <;> simp [f,D,hv]
  have h0 : (U.filter fun v => f v = none) = ∅ := by
    ext v
    by_cases hv : v ∈ U <;> simp [f,hv]
  have hf : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u = f v := by
    intro u hu' v hv h
    simp only [f,hu',hv,↓reduceDIte]
    exact congrArg some (ConnectedComponent.sound (show H.Adj ⟨u,hu'⟩ ⟨v,hv⟩ from h).reachable)
  have hc : ∀ i, (U.filter fun v => f v = i).Nonempty →
      (G.induce ((U.filter fun v => f v = i) : Set α)).Connected := by
    rintro (_ | c)
    · simp [h0]
    rw [hd]
    intro hne
    let e : c.toSimpleGraph →g G.induce (D c : Set α) :=
      ⟨fun v => ⟨v.1.1,mem_filter.mpr ⟨v.1.2,v.1.2,v.2⟩⟩,fun h => h⟩
    have he : Function.Surjective e := by
      rintro ⟨v,hv⟩
      obtain ⟨hv',he'⟩ := (mem_filter.mp hv).2
      exact ⟨⟨⟨v,hv'⟩,he'⟩,rfl⟩
    let : Nonempty ↥(D c : Set α) := ⟨⟨_,hne.choose_spec⟩⟩
    constructor
    intro v w
    obtain ⟨v,rfl⟩ := he v
    obtain ⟨w,rfl⟩ := he w
    obtain ⟨p⟩ := c.connected_toSimpleGraph v w
    exact ⟨p.map e⟩
  have hl := labeled_bound G hconn hκ hk ht S U hu f hf hc
  rw [Fintype.sum_option,h0,sum_empty,Nat.zero_div,zero_add] at hl
  simp only [hd] at hl
  exact hl

end WOW199
