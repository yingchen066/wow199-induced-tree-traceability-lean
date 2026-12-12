/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.MixedCut

/-!
# Paying for deleted groups by pairs of component incidences

Group some deleted vertices so that no edge crosses between groups.
A group with at most one incidence can be restored without merging any
components. For a group with d ≥ 2 incidences, d ≤ 3⌊d/2⌋.
-/

@[expose] public section
namespace WOW199
open Finset SimpleGraph

/-- Restore groups with zero or one incidence. If the total charge is one,
the retained set consists of exactly one group. -/
lemma restore_sparse_groups {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph α) (S U : Finset α) (hu : U ⊆ S) (f : α → ι)
    (hf : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u = f v) :
    let b := ∑ i, (∑ v ∈ U with f v = i, (compNbhd G S v).card) / 2
    ∃ R W : Finset α, W ⊆ R ∧ R \ W = S \ U ∧
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤
        Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent ∧
      (∑ w ∈ W, (compNbhd G R w).card) ≤ 3*b ∧
      (b = 0 → W = ∅) ∧
      (b = 1 → ∃ i, W = U.filter (fun v => f v = i) ∧ W.Nonempty) := by
  intro b
  classical
  let M := compNbhd G S
  let A (i : ι) := U.filter fun v => f v = i
  let d (i : ι) := ∑ v ∈ A i, (M v).card
  let W := U.filter fun v => 2 ≤ d (f v)
  let R := (S \ U) ∪ W
  have hw : W ⊆ U := filter_subset _ _
  have hwr : W ⊆ R := subset_union_right
  have hrs : R ⊆ S := union_subset sdiff_subset (hw.trans hu)
  have hlow (u : α) (hur : u ∉ R) (hus : u ∈ S) : u ∈ U ∧ d (f u) ≤ 1 := by
    have h1 : u ∈ U := by
      by_contra hn
      exact hur (mem_union_left _ (mem_sdiff.mpr ⟨hus,hn⟩))
    exact ⟨h1,by
      by_contra! h2
      exact hur (hwr (mem_filter.mpr ⟨h1,h2⟩))⟩
  let H := G.induce ((S : Set α)ᶜ)
  let J := G.induce ((R : Set α)ᶜ)
  let inc : H →g J := ⟨fun v => ⟨v.1,fun hr => v.2 (hrs hr)⟩,fun h => h⟩
  -- Each restored group is labelled by its (empty or singleton) neighborhood.
  let label := fun u : ↥((R : Set α)ᶜ) =>
    if h : u.1 ∈ S then (A (f u.1)).biUnion M else {H.connectedComponentMk ⟨u.1,h⟩}
  have heq (u v : ↥((R : Set α)ᶜ)) (h : J.Adj u v)
      (hus : u.1 ∈ S) (hvs : v.1 ∉ S) : label u = label v := by
    obtain ⟨huU,hdu⟩ := hlow _ u.2 hus
    simp only [label, hus, hvs, ↓reduceDIte]
    symm
    apply eq_of_subset_of_card_le
    · apply singleton_subset_iff.mpr
      exact mem_biUnion.mpr ⟨u.1,mem_filter.mpr ⟨huU,rfl⟩,
        mem_compNbhd.mpr ⟨⟨v.1,hvs⟩,rfl,h⟩⟩
    · rw [card_singleton]
      exact card_biUnion_le.trans hdu
  have hedge : ∀ u v, J.Adj u v → label u = label v := by
    intro u v h
    by_cases hus : u.1 ∈ S
    · by_cases hvs : v.1 ∈ S
      · have hg := hf _ (hlow _ u.2 hus).1 _ (hlow _ v.2 hvs).1 h
        simp only [label,hus,hvs,↓reduceDIte,hg]
      · exact heq u v h hus hvs
    · by_cases hvs : v.1 ∈ S
      · exact (heq v u h.symm hvs hus).symm
      · simp only [label,hus,hvs,↓reduceDIte]
        have ha : H.Adj ⟨u.1,hus⟩ ⟨v.1,hvs⟩ := h
        rw [ConnectedComponent.sound ha.reachable]
  have hwalk : ∀ {u v}, J.Walk u v → label u = label v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hedge _ _ h).trans ih
  have hinj : Function.Injective (ConnectedComponent.map inc) := by
    intro c c' he
    induction c using ConnectedComponent.ind with
    | _ v =>
      induction c' using ConnectedComponent.ind with
      | _ w =>
        rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk] at he
        obtain ⟨p⟩ := ConnectedComponent.exact he
        have ht := hwalk p
        have hlabel (x : ↥((S : Set α)ᶜ)) : label (inc x) = {H.connectedComponentMk x} := by
          unfold label
          rw [dite_eq_right (show (inc x).1 ∉ S from x.2)]
          rfl
        rw [hlabel,hlabel] at ht
        exact singleton_inj.mp ht
  have hcard : Nat.card H.ConnectedComponent ≤ Nat.card J.ConnectedComponent := by
    let : Finite J.ConnectedComponent := Finite.of_surjective J.connectedComponentMk Quot.exists_rep
    exact Nat.card_le_card_of_injective _ hinj
  -- A retained exceptional vertex has no neighbor in a restored group.
  have hwrow : ∀ w ∈ W, (compNbhd G R w).card ≤ (M w).card := by
    intro w hw'
    have hs : compNbhd G R w ⊆ (M w).image (ConnectedComponent.map inc) := by
      intro c hc
      obtain ⟨v,hv,hv'⟩ := mem_compNbhd.mp hc
      have hvs : v.1 ∉ S := by
        intro hvS
        have hg := hf w (hw hw') _ (hlow _ v.2 hvS).1 hv'
        have hd := (mem_filter.mp hw').2
        rw [hg] at hd
        have := (hlow _ v.2 hvS).2
        omega
      exact mem_image.mpr ⟨H.connectedComponentMk ⟨v.1,hvs⟩,
        mem_compNbhd.mpr ⟨⟨v.1,hvs⟩,rfl,hv'⟩,hv⟩
    exact (card_le_card hs).trans card_image_le
  have hsum : ∑ w ∈ W, (compNbhd G R w).card ≤ 3 * ∑ i, d i / 2 := by
    apply (sum_le_sum hwrow).trans
    rw [← sum_fiberwise W f (fun v => (M v).card), mul_sum]
    apply sum_le_sum
    intro i _
    by_cases h : 2 ≤ d i
    · have hs : (W.filter fun v => f v = i) ⊆ A i := filter_subset_filter _ hw
      exact (sum_le_sum_of_subset hs).trans (show d i ≤ 3*(d i/2) by omega)
    · have he : (W.filter fun v => f v = i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hh := (mem_filter.mp (mem_filter.mp hv).1).2
        exact h ((mem_filter.mp hv).2 ▸ hh)
      simp [he]
  have hRW : R \ W = S \ U := by
    ext v
    simp only [R,mem_sdiff,mem_union]
    grind
  refine ⟨R,W,hwr,hRW,hcard,hsum,?_,?_⟩
  · intro h
    exact eq_empty_iff_forall_notMem.mpr fun v hv => by
      have hl : d (f v)/2 ≤ b := single_le_sum (f := fun i => d i / 2)
        (fun _ _ => Nat.zero_le _) (mem_univ _)
      have := (mem_filter.mp hv).2
      omega
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, 2 ≤ d i := by
      by_contra! hh
      have h0 : b = 0 := sum_eq_zero fun j _ => Nat.div_eq_of_lt (hh j)
      omega
    have he : W = A i := by
      ext v
      simp only [W,A,mem_filter]
      constructor
      · rintro ⟨hv,hv'⟩
        refine ⟨hv,?_⟩
        by_contra hne
        have hl : d (f v)/2 + d i/2 ≤ b := by
          rw [← sum_pair (f := fun j => d j / 2) hne]
          exact sum_le_sum_of_subset (subset_univ _)
        omega
      · rintro ⟨hv,hv'⟩
        exact ⟨hv,hv'.symm ▸ hi⟩
    refine ⟨i,he,?_⟩
    rw [he]
    by_contra! hn
    unfold d at hi
    simp [hn] at hi

/-- For any partition of the exceptional vertices U into mutually
anticomplete parts, charge each part half its incidence count, rounded down.
An incidence counts a vertex and an adjacent component only once, regardless
of how many edges join them. -/
theorem grouped_component_bound {α ι : Type*}
    [Fintype α] [DecidableEq α] [Nontrivial α] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 3 ≤ vertexConnectivity G)
    (S U : Finset α) (hu : U ⊆ S) (f : α → ι)
    (hf : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u = f v) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤
      (S \ U).card + 1 + ∑ i, (∑ v ∈ U with f v = i, (compNbhd G S v).card) / 2 := by
  obtain ⟨R,W,hwr,hRW,hcard,hsum,_⟩ := restore_sparse_groups G S U hu f hf
  have hb := mixed_cut_three_incidence G hconn hκ hk R W hwr hsum
  rw [hRW] at hb
  exact hcard.trans hb
end WOW199
