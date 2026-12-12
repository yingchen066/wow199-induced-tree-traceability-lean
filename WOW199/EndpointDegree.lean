/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EndpointMatching
public import WOW199.MaximalCut
public import WOW199.WeightedIncidence

/-!
# The degrees of possible endpoints

For a traceable proper set B let E be the set of possible endpoints.
Suppose every neighbor of E lies in B. Counting the independent endpoints
exposed by external pivots bounds κ in terms of the maximum degree on E
whenever B minus E is a minimum cut.
-/

@[expose] public section
namespace WOW199.Rotation
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {B E I : Finset α} {k d : ℕ}

/-- Every neighbor of u outside E exposes an independent endpoint,
and the fixed last vertex gives one more. -/
theorem external_independent
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v) (hs : E ⊂ B)
    (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B) {u : α} (hu : u ∈ E) :
    ∃ I : Finset α, I ⊆ E ∧ G.IsIndepSet (I : Set α) ∧
      vertexConnectivity G + 1 ≤ I.card + (E.filter (G.Adj u)).card := by
  obtain ⟨n,⟨q⟩⟩ := of_start ((he u).mp hu)
  let p := q.back
  have hp : p.v 0 = u := by change q.v (n-0) = _; simpa using q.last
  obtain ⟨I,hI,hi,hsize,_⟩ :=
    p.later_independent he hs (q.endpoint he hs).1 0
  refine ⟨I,hI,hi,?_⟩
  let U := p.later E 0
  have hsub : univ.filter (G.Adj u) ⊆ (U.image fun i => p.v (i+1)) ∪ E.filter (G.Adj u) := by
    intro y hy
    have ha := (mem_filter.mp hy).2
    by_cases hv : y ∈ E
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,ha⟩)
    obtain ⟨i,hi,rfl⟩ := p.onto y (hnb u hu y ha)
    cases i with
    | zero => exact (ha.ne hp.symm).elim
    | succ i =>
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,Nat.zero_le i,
        hi,hv,p,fun _ _ => rfl,by rwa [hp]⟩,rfl⟩)
  have hh : vertexConnectivity G ≤ U.card + (E.filter (G.Adj u)).card :=
    (IndependentClosure.min_degree G u).trans ((card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)))
  rw [hsize]
  change vertexConnectivity G + 1 ≤ U.card + 1 + _
  omega

theorem endpoint_degree_le (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 3 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hs : E ⊂ B) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (u : α) (hu : u ∈ E) :
    (E.filter (G.Adj u)).card + vertexConnectivity G + 2 ≤ E.card := by
  obtain ⟨hl,hs'⟩ := fixed_endpoint hconn hκ hk hno he hs hout hnb hu
  have hle := hl.trans (card_le_card hs')
  have hsum := card_filter_add_card_filter_not (s := E.erase u) (G.Adj u)
  have hsmall : E.filter (G.Adj u) ⊆ (E.erase u).filter (G.Adj u) := by
    intro v hv
    obtain ⟨h,e⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨e.ne.symm,h⟩,e⟩
  have := card_le_card hsmall
  have := card_erase_of_mem hu
  omega

omit [Nontrivial α] [Fintype α] [DecidableEq α] in
private lemma transpose (G : SimpleGraph α) (I S : Finset α) :
    (∑ x ∈ S, (I.filter (G.Adj x)).card) = ∑ y ∈ I, (S.filter (G.Adj y)).card := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [adj_comm]

omit [Nontrivial α] [Fintype α] in
private lemma internal (hI : I ⊆ E) (hi : G.IsIndepSet (I : Set α))
    (hd : ∀ u ∈ E, (E.filter (G.Adj u)).card ≤ d) :
    (∑ u ∈ I, (E.filter (G.Adj u)).card) ≤ (E \ I).card * d := by
  have hh (u) (hu : u ∈ I) : E.filter (G.Adj u) = (E \ I).filter (G.Adj u) := by
    ext y
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun ⟨hy,e⟩ => ⟨⟨hy,fun h => hi hu h e.ne e⟩,e⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [sum_congr rfl (fun u hu => congrArg Finset.card (hh u hu)),← transpose]
  have hle := sum_le_sum (s := E \ I) fun u hu =>
    (card_le_card (filter_subset_filter (G.Adj u) hI)).trans (hd u (mem_sdiff.mp hu).1)
  simpa using hle


/-- Every component outside B has at least κ contacts in B minus E,
even if the exterior is connected. -/
theorem exterior_column (hs : E ⊆ B) (hne : E.Nonempty)
    (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (c : (G.induce ((B : Set α)ᶜ)).ConnectedComponent) :
    vertexConnectivity G ≤ (univ.filter fun x : ↥(B \ E) => c ∈ compNbhd G B x.val).card := by
  let H := G.induce ((B : Set α)ᶜ)
  let A := cutPart G B c
  let T := (B \ E).filter fun x => c ∈ compNbhd G B x
  obtain ⟨a,ha⟩ := Quot.exists_rep c
  have ha' : A.Nonempty := ⟨a.1,mem_cutPart.mpr ⟨a.2,ha⟩⟩
  obtain ⟨z,hz⟩ := hne
  have hz' : z ∉ A ∪ T := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (mem_cutPart.mp h).choose (hs hz)
    · exact (mem_sdiff.mp (mem_filter.mp h).1).2 hz
  have ht : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A ∪ T := by
    intro u hu v e
    obtain ⟨hu',he⟩ := mem_cutPart.mp hu
    by_cases hv : v ∈ B
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,fun h =>
        hu' (hnb v h u e.symm)⟩,mem_compNbhd.mpr ⟨⟨u,hu'⟩,he,e.symm⟩⟩)
    have hh : H.Adj ⟨v,hv⟩ ⟨u,hu'⟩ := e.symm
    exact mem_union_left _ (mem_cutPart.mpr ⟨hv,(ConnectedComponent.sound hh.reachable).trans he⟩)
  have hh := CycleSplice.cut ha' subset_union_left ⟨z,hz'⟩ ht
  have hsub : (A ∪ T) \ A ⊆ T :=
    fun _ hv => (mem_union.mp (mem_sdiff.mp hv).1).resolve_left (mem_sdiff.mp hv).2
  refine (hh.trans (card_le_card hsub)).trans_eq ?_
  unfold T
  rw [card_filter,card_filter]
  exact (sum_coe_sort (B \ E) (fun x => if c ∈ compNbhd G B x then 1 else 0)).symm

omit [Nontrivial α] in
/-- Simultaneously attach every neighboring independent endpoint
and all the available exterior branches. -/
lemma exterior_row (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hs : E ⊆ B)
    (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hI : I ⊆ E) (hi : G.IsIndepSet (I : Set α))
    (w : (G.induce ((B : Set α)ᶜ)).ConnectedComponent → ℕ)
    (hw : ∀ x ∈ B, ∀ c ∈ compNbhd G B x, w c ≤ compBranchWeight G B x c)
    (x : α) (hx : x ∈ B \ E) :
    (I.filter (G.Adj x)).card + ∑ c ∈ compNbhd G B x, w c ≤ vertexConnectivity G + 1 := by
  let L := I.filter (G.Adj x)
  have hL : L ⊆ E := (filter_subset _ _).trans hI
  have hstar := isTree_induce_star x L (fun _ h => (mem_filter.mp h).2)
    (hi.mono (filter_subset _ _))
  have hh := private_components_weight w hw (compNbhd G B x) (insert x L) hstar (by
    intro c hc
    refine ⟨x,mem_insert_self _ _,(mem_sdiff.mp hx).1,hc,?_⟩
    intro y hy _ hcy
    rcases mem_insert.mp hy with he|hy
    · exact he
    obtain ⟨v,_,e⟩ := mem_compNbhd.mp hcy
    exact (v.2 (hnb _ (hL hy) _ e)).elim) (by
      intro u hu hub
      rcases mem_insert.mp hu with he|hu
      · exact (hub (he.symm ▸ (mem_sdiff.mp hx).1)).elim
      · exact (hub (hs (hL hu))).elim)
  rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hx).2 (hL h))] at hh
  change L.card + _ ≤ _
  omega

/-- If an independent set of endpoints has size i, its degree demand
and the exterior branch demand must fit in the same inequality. -/
theorem endpoint_weight (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hs : E ⊆ B) (hne : E.Nonempty) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hI : I ⊆ E) (hi : G.IsIndepSet (I : Set α))
    (hd : ∀ u ∈ E, (E.filter (G.Adj u)).card ≤ d)
    [Fintype (G.induce ((B : Set α)ᶜ)).ConnectedComponent]
    (w : (G.induce ((B : Set α)ᶜ)).ConnectedComponent → ℕ)
    (hw : ∀ x ∈ B, ∀ c ∈ compNbhd G B x, w c ≤ compBranchWeight G B x c) :
    (I.card + ∑ c, w c) * vertexConnectivity G ≤ (E \ I).card * d +
      (B \ E).card * (vertexConnectivity G + 1) := by
  let M (x : ↥(B \ E)) := compNbhd G B x.1
  have h0 := WeightedIncidence.total M w (exterior_column hs hne hnb)
  rw [sum_coe_sort (B \ E) (fun x => ∑ c ∈ compNbhd G B x, w c)] at h0
  have h1 := sum_le_sum (s := B \ E) (exterior_row hκ hs hnb hI hi w hw)
  simp only [sum_const,smul_eq_mul,sum_add_distrib] at h1
  rw [transpose] at h1
  have h2 := internal hI hi hd
  have h3 := sum_le_sum (s := I) (fun u hu => show vertexConnectivity G ≤
      (E.filter (G.Adj u)).card + ((B \ E).filter (G.Adj u)).card from by
    refine (IndependentClosure.min_degree G u).trans ?_
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro v hv
    have ha := (mem_filter.mp hv).2
    by_cases h : v ∈ E
    · exact mem_union_left _ (mem_filter.mpr ⟨h,ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hnb u (hI hu) v ha,h⟩,ha⟩))
  simp only [sum_const,smul_eq_mul,sum_add_distrib] at h3
  linarith only [h0,h1,h2,h3]

private lemma minimum_count (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hs : E ⊆ B) (hne : E.Nonempty) (hout : ∃ v, v ∉ B)
    (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hc : (B \ E).card = vertexConnectivity G)
    (hI : I ⊆ E) (hi : G.IsIndepSet (I : Set α))
    (hd : ∀ u ∈ E, (E.filter (G.Adj u)).card ≤ d) :
    I.card * vertexConnectivity G ≤ (E \ I).card * d +
      vertexConnectivity G * vertexConnectivity G := by
  let H := G.induce ((B : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨v,hv⟩ := hout
  let a := H.connectedComponentMk ⟨v,hv⟩
  have hh := endpoint_weight hκ hs hne hnb hI hi hd (fun c => if c = a then 1 else 0)
    (fun _ _ _ h => by split; exact Equality.branch_one h; omega)
  simp only [hc,sum_ite_eq',mem_univ,↓reduceIte] at hh
  linarith only [hh]

private lemma degree_arithmetic {a i j : ℕ} (hpos : 1 ≤ a) (had : a ≤ d)
    (hsize : i+j = k+d+2) (hlarge : k+1 ≤ i+a) (hsum : i*a ≤ j*d) :
    k ≤ d*(d+2) := by
  have hj : j ≤ d+1+a := by omega
  have ha : a ≤ d*d+d := by omega
  have hm : 0 ≤ ((a:ℤ)-1)*((d:ℤ)*d+d-a) := by
    zify at ha
    exact mul_nonneg (by omega) (by omega)
  have h1 := Nat.mul_le_mul_right a hlarge
  have h2 := Nat.mul_le_mul_right d hj
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < a)
  zify at h1 h2 hsum ⊢
  linarith only [h1,h2,hsum,hm]

omit [Nontrivial α] in
private lemma few_neighbors (hI : I ⊆ E) (hi : G.IsIndepSet (I : Set α))
    (hd : ∀ u ∈ E, (E.filter (G.Adj u)).card ≤ d) :
    I.card ≤ (E.filter (fun u => ∀ v ∈ E, ¬G.Adj u v)).card + (E \ I).card * d := by
  let P := fun u => ∀ v ∈ E, ¬G.Adj u v
  have hh : (I.filter fun u => ¬ P u).card ≤ ∑ u ∈ I, (E.filter (G.Adj u)).card := by
    rw [card_filter]
    apply sum_le_sum
    intro u _
    split
    · rename_i h
      unfold P at h
      push Not at h
      obtain ⟨v,hv,e⟩ := h
      exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩
    · exact Nat.zero_le _
  rw [← card_filter_add_card_filter_not (s := I) P]
  exact Nat.add_le_add (card_le_card (filter_subset_filter P hI))
    (hh.trans (internal hI hi hd))

/-- Put d = |E| − κ − 2. If κ exceeds d(d+2), E contains many isolated
vertices and the cut B minus E is strictly larger than a minimum cut. -/
theorem small_endpoint_excess (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 3 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hne : E.Nonempty) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hsize : E.card = vertexConnectivity G + d + 2)
    (hsmall : d*(d+2) < vertexConnectivity G) :
    vertexConnectivity G < (B \ E).card ∧
      vertexConnectivity G + 1 ≤
        (E.filter (fun u => ∀ v ∈ E, ¬G.Adj u v)).card + (d+1)*d := by
  set k := vertexConnectivity G
  have hs : E ⊆ B := fun v hv => CycleSplice.mem ((he v).mp hv)
  have hcut := CycleSplice.cut hne hs hout hnb
  have hss : E ⊂ B := by
    refine ⟨hs,fun h => ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at hcut
    omega
  have hd (u) (hu : u ∈ E) : (E.filter (G.Adj u)).card ≤ d := by
    have hh := endpoint_degree_le hconn hκ hk hno he hss hout hnb u hu
    omega
  obtain ⟨u,hu,hmin⟩ := exists_min_image E (fun v => (E.filter (G.Adj v)).card) hne
  let a := (E.filter (G.Adj u)).card
  obtain ⟨I,hI,hi,hlarge⟩ := external_independent he hss hnb hu
  have hsize' : I.card + (E \ I).card = k+d+2 := by
    rw [add_comm,card_sdiff_add_card_eq_card hI,hsize]
  have ha : a = 0 := by
    by_contra h
    have hsum : I.card*a ≤ (E \ I).card*d := by
      refine le_trans ?_ (internal hI hi hd)
      simpa [a] using sum_le_sum (s := I) (fun v hv => hmin v (hI hv))
    exact hsmall.not_ge (degree_arithmetic (by omega : 1 ≤ a) (hd u hu) hsize' hlarge hsum)
  change k+1 ≤ I.card+a at hlarge
  have hj : (E \ I).card ≤ d+1 := by omega
  have ht := Nat.mul_le_mul_right d hj
  constructor
  · apply lt_of_le_of_ne hcut
    intro hc
    have hi' := minimum_count hκ hs hne hout hnb hc.symm hI hi hd
    have hh := Nat.mul_le_mul_right k (show k+1 ≤ I.card by omega)
    nlinarith
  · exact (show k+1 ≤ I.card by omega).trans
      ((few_neighbors hI hi hd).trans (Nat.add_le_add_left ht _))

end WOW199.Rotation
