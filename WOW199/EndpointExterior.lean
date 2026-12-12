/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EndpointDegree
public import WOW199.AlphaK3Main
public import WOW199.SmallEquality

/-!
# Exterior demand for short paths

If an independent set has size at least κ + 4 and B is a short
traceable set with many possible endpoints, the exterior of B must
contain two nonadjacent vertices. The two vertices give a weight of
two even if they belong to the same component.
-/

@[expose] public section

namespace WOW199.Rotation
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {B E I J : Finset α}
    {x : α} {n d k : ℕ}

lemma Path.half (p : Path G B x n) (hi : G.IsIndepSet (I : Set α))
    (hs : I ⊆ B) (hx : x ∉ I) : 2*I.card ≤ B.card := by
  let T := (range n).filter fun i => p.v i ∈ I
  have ht (i) (h : i ∈ T) : i < n := mem_range.mp (mem_filter.mp h).1
  have hl : I ⊆ T.image p.v := by
    intro y hy
    obtain ⟨i,h,he⟩ := p.onto _ (hs hy)
    have hne : i ≠ n := fun e =>
      hx ((he.symm.trans ((congrArg p.v e).trans p.last)) ▸ hy)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne h hne),he.symm ▸ hy⟩,he⟩
  have hcard := (card_le_card hl).trans card_image_le
  have hu : T.card ≤ (B \ I).card := by
    apply card_le_card_of_injOn (fun i => p.v (i+1))
    · intro i h
      exact mem_sdiff.mpr ⟨p.mem _ (ht i h),fun hv =>
        hi (mem_filter.mp h).2 hv (p.step i (ht i h)).ne (p.step i (ht i h))⟩
    · intro i h j h' he
      exact Nat.succ.inj (p.inj (ht i h) (ht j h') he)
  have := card_sdiff_add_card_eq_card hs
  omega

lemma exterior_pair (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hbig : k+4 ≤ E.card) (hsize : B.card ≤ 2*k+5)
    (hj : G.IsIndepSet (J : Set α)) (hJ : k+4 ≤ J.card) :
    ∃ u ∉ B, ∃ v ∉ B, u ≠ v ∧ ¬G.Adj u v := by
  have hI : G.IsIndepSet (J ∩ B : Finset α) := hj.mono inter_subset_left
  have hne : E.Nonempty := card_pos.mp (by omega)
  have hhalf : (J ∩ B).card ≤ k+3 := by
    obtain ⟨a,ha⟩ := hne
    obtain ⟨n,⟨p⟩⟩ := of_start ((he a).mp ha)
    have hh := p.half (hI.mono (erase_subset a _))
      ((erase_subset a _).trans inter_subset_right) (notMem_erase a _)
    have := card_le_card (show J ∩ B ⊆ insert a ((J ∩ B).erase a) from by
      intro u hu
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun h => mem_erase.mpr ⟨h,hu⟩))
    have := card_insert_le a ((J ∩ B).erase a)
    omega
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬ E ⊆ J ∩ B from fun h => by
    have := card_le_card h; omega)
  obtain ⟨n,⟨p⟩⟩ := of_start ((he x).mp hx)
  have := p.half hI inter_subset_right hx'
  have := card_inter_add_card_sdiff J B
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (show 1 < (J \ B).card by omega)
  exact ⟨u,(mem_sdiff.mp hu).2,v,(mem_sdiff.mp hv).2,hne,
    hj (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 hne⟩

variable [Fintype α] [Nontrivial α]

/-- A nonadjacent exterior pair costs two units in the endpoint count,
regardless of which components contain the pair. -/
theorem pair_count (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hs : E ⊆ B) (hne : E.Nonempty) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hI : I ⊆ E) (hi : G.IsIndepSet (I : Set α))
    (hd : ∀ u ∈ E, (E.filter (G.Adj u)).card ≤ d)
    {u v : α} (hu : u ∉ B) (hv : v ∉ B) (huv : u ≠ v) (hna : ¬G.Adj u v) :
    (I.card+2) * vertexConnectivity G ≤ (E \ I).card * d +
      (B \ E).card * (vertexConnectivity G+1) := by
  let H := G.induce ((B : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let a := H.connectedComponentMk ⟨u,hu⟩
  let b := H.connectedComponentMk ⟨v,hv⟩
  let w := fun c => (if c = a then 1 else 0) + (if c = b then 1 else 0)
  have hw : ∀ x ∈ B, ∀ c ∈ compNbhd G B x, w c ≤ compBranchWeight G B x c := by
    intro x hx c hc
    have hl := Equality.branch_one hc
    unfold w
    split <;> split
    · rename_i ha hb
      by_contra! h
      have ht := (Equality.branch_one_complete hx hc (by omega)).1
      exact hna (ht (show ∃ h : u ∉ B, H.connectedComponentMk ⟨u,h⟩ = c from ⟨hu,ha.symm⟩)
        (show ∃ h : v ∉ B, H.connectedComponentMk ⟨v,h⟩ = c from ⟨hv,hb.symm⟩) huv)
    all_goals omega
  have h := endpoint_weight hκ hs hne hnb hI hi hd w hw
  simpa only [w,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte] using h


/-- If there are few possible endpoints, the cut separating them
from the exterior has too many components to be small. -/
theorem sparse_cut_bound (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 9 ≤ vertexConnectivity G) (hno : ¬ HasHamiltonianPath G)
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hne : E.Nonempty) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hc : E.card ≤ vertexConnectivity G + 3) :
    2*vertexConnectivity G + 6 ≤ B.card := by
  let D := B \ E
  have hs : E ⊆ B := fun v h => CycleSplice.mem ((he v).mp h)
  have hsum : D.card + E.card = B.card := card_sdiff_add_card_eq_card hs
  obtain ⟨hemin,hdmin,_,_⟩ := confined hconn hκ (by omega) hno he hne hout hnb
  change vertexConnectivity G ≤ D.card at hdmin
  have hss : E ⊂ B := by
    refine ⟨hs,fun h => ?_⟩
    unfold D at hdmin
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at hdmin
    omega
  by_contra! hsmall
  have hle : D.card ≤ Nat.card (G.induce ((D : Set α)ᶜ)).ConnectedComponent := by
    by_cases hm : E.card = vertexConnectivity G + 2
    · have hi : G.IsIndepSet (E : Set α) := by
        intro u hu v hv _ e
        have hh := endpoint_degree_le hconn hκ (by omega) hno he hss hout hnb u hu
        have : 0 < (E.filter (G.Adj u)).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩
        omega
      have hcl : Clustered G E := fun _ hu _ hv _ _ ha _ => (hi hu hv ha.ne ha).elim
      exact (show D.card ≤ E.card+1 by omega).trans
        (hcl.separated hs hout hnb Subset.rfl hi)
    · exact (show D.card ≤ vertexConnectivity G + 2 by omega).trans
        (sparse_components hconn hκ (by omega) hno he hne hout hnb hc)
  have ht := wow199_one_tough_of_not_traceable G hconn hκ hno D (card_pos.mp (by omega))
  exact hno (wow199_small_equality G hconn hκ (by omega) D (by omega)
    (le_antisymm ht hle) (by omega) (by omega))

theorem four_extra (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 9 ≤ vertexConnectivity G) (hno : ¬ HasHamiltonianPath G)
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hne : E.Nonempty) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hc : E.card = vertexConnectivity G + 4)
    (hj : G.IsIndepSet (J : Set α)) (hJ : vertexConnectivity G+4 ≤ J.card) :
    2*vertexConnectivity G + 6 ≤ B.card := by
  have hs : E ⊆ B := fun v h => CycleSplice.mem ((he v).mp h)
  have hsum := card_sdiff_add_card_eq_card hs
  obtain ⟨hmin,hiso⟩ := small_endpoint_excess (d := 2) hconn hκ (by omega)
    hno he hne hout hnb (by omega) (by omega)
  have hss : E ⊂ B := by
    refine ⟨hs,fun h => ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at hmin
    omega
  by_contra! hsmall
  obtain ⟨u,hu,v,hv,huv,hna⟩ := exterior_pair he (by omega) (by omega) hj hJ
  have hn : (E.filter (fun u => ∀ v ∈ E, ¬G.Adj u v)).Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hn
  obtain ⟨ha,hiso'⟩ := mem_filter.mp ha
  obtain ⟨I,hI,hi,hlarge⟩ := external_independent he hss hnb ha
  have heq : E.filter (G.Adj a) = ∅ := by
    exact filter_eq_empty_iff.mpr hiso'
  rw [heq,card_empty,add_zero] at hlarge
  have hd (x) (hx : x ∈ E) : (E.filter (G.Adj x)).card ≤ 2 := by
    have := endpoint_degree_le hconn hκ (by omega) hno he hss hout hnb x hx
    omega
  have hh := pair_count hκ hs hne hnb hI hi hd hu hv huv hna
  have := card_sdiff_add_card_eq_card hI
  have hi' : (E \ I).card ≤ 3 := by omega
  have hl := Nat.mul_le_mul_right (vertexConnectivity G)
    (show vertexConnectivity G+3 ≤ I.card+2 by omega)
  have hub := Nat.mul_le_mul_right (vertexConnectivity G + 1)
    (show (B \ E).card ≤ vertexConnectivity G+1 by omega)
  linarith only [hl,hub,hi',hh,hk]

theorem confined_strengthened (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 9 ≤ vertexConnectivity G) (hno : ¬ HasHamiltonianPath G)
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hne : E.Nonempty) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B)
    (hj : G.IsIndepSet (J : Set α)) (hJ : vertexConnectivity G+4 ≤ J.card) :
    2*vertexConnectivity G + 5 ≤ B.card ∧
      (16 ≤ vertexConnectivity G → 2*vertexConnectivity G + 6 ≤ B.card) := by
  by_cases ht : E.card ≤ vertexConnectivity G + 3
  · have := sparse_cut_bound hconn hκ hk hno he hne hout hnb ht
    omega
  by_cases hf : E.card = vertexConnectivity G + 4
  · have := four_extra hconn hκ hk hno he hne hout hnb hf hj hJ
    omega
  have hs : E ⊆ B := fun v h => CycleSplice.mem ((he v).mp h)
  have hsum := card_sdiff_add_card_eq_card hs
  have hmin := CycleSplice.cut hne hs hout hnb
  refine ⟨by omega,fun hk' => ?_⟩
  by_contra! hsmall
  have := (small_endpoint_excess (d := 3) hconn hκ (by omega) hno he hne hout hnb
    (by omega) (by omega)).1
  omega

end WOW199.Rotation

namespace WOW199
open SimpleGraph Finset

/-- A lower bound on the order of a path with all possible endpoints
confined to the path's vertex set, in a putative counterexample. -/
def pathOrderBound (k : ℕ) : ℕ := 2*k + if 16 ≤ k then 6 else if 9 ≤ k then 5 else 4

lemma pathOrderBound_le (k : ℕ) : 2*k + 4 ≤ pathOrderBound k := by
  unfold pathOrderBound
  split_ifs <;> omega

theorem Rotation.confined_length
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {B E : Finset α}
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (hno : ¬ HasHamiltonianPath G)
    (he : ∀ v, v ∈ E ↔ CycleSplice.starts G B v)
    (hne : E.Nonempty) (hout : ∃ v, v ∉ B) (hnb : ∀ u ∈ E, ∀ v, G.Adj u v → v ∈ B) :
    pathOrderBound (vertexConnectivity G) ≤ B.card := by
  by_cases h9 : 9 ≤ vertexConnectivity G
  · have hj : ∃ J : Finset α, G.IsIndepSet (J : Set α) ∧ vertexConnectivity G+4 ≤ J.card := by
      by_contra! h
      exact hno (wow199_traceable_of_alpha_le_kappa_add_three G hconn hκ
        (fun J hJ => by have := h J hJ; omega))
    obtain ⟨J,hJ,hsize⟩ := hj
    have := Rotation.confined_strengthened hconn hκ h9 hno he hne hout hnb hJ hsize
    unfold pathOrderBound
    split_ifs <;> omega
  have := Rotation.confined_order hconn hκ hk hno he hne hout hnb
  unfold pathOrderBound
  split_ifs <;> omega

end WOW199
