/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ExchangeBound

/-!
# Traceability from a maximum independent set and degree bounds

For a maximum independent set I of size i, write s = n-i = k+r = i+c.
Assume minimum degree at least k and at most k+1 neighbors in I at
each vertex outside I. If k ≥ r+2c+3, or k ≥ 2r+2 and i ≥ k+4, path
closure produces a complete join with enough disjoint triples on the
other side to span the graph.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset AnchoredPaths
namespace IndependentClosure

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
  {I S H L : Finset α} {k r c : ℕ}

private lemma arithmetic {i s h b w d : ℕ}
    (hs : s = k+r) (hc : s = i+c) (hsum : s = h+b+w)
    (hw : c+2 ≤ w) (hd : d ≤ r) (hd' : d ≤ 2*b+1)
    (hinc : i*k ≤ h*(k+1)+b*r+w*d) (hk : r+2*c+3 ≤ k) : False := by
  have h1 : (c+2)*(k+1) + w*d ≤ w*(k+1) + (c+2)*d := by
    nlinarith [Nat.mul_le_mul hw (show d ≤ k+1 by omega)]
  have h2 := Nat.mul_le_mul_left (c+2) hd'
  have h3 := Nat.mul_le_mul_left b hk
  have h4 := congrArg (fun z => z*k) (hc.symm.trans hsum)
  nlinarith

open scoped Classical in
private lemma pack_step (hs : S.card = k+r) (hc : S.card = I.card+c)
    (hl : L ⊆ S) (hr : ∀ x ∈ L, (I.filter (G.Adj x)).card ≤ r)
    (hu : ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ k+1)
    (hinc : I.card*k ≤ ∑ x ∈ S, (I.filter (G.Adj x)).card)
    (hk : r+2*c+3 ≤ k) {R T : Finset α} (p : Packed G R T)
    (hR : R ⊆ L) (hsmall : c+2 ≤ (L \ R).card) :
    ∃ x ∈ L \ R, 1 < ((I.filter (G.Adj x)) \ T).card := by
  classical
  by_contra! h
  let f := fun x => (I.filter (G.Adj x)).card
  let d := min r (2*R.card+1)
  have hw (x) (hx : x ∈ L \ R) : f x ≤ d := by
    refine le_min (hr _ (mem_sdiff.mp hx).1) ?_
    have he := card_sdiff_add_card_inter (I.filter (G.Adj x)) T
    have ht := card_le_card (inter_subset_right (s₁ := I.filter (G.Adj x)) (s₂ := T))
    have := p.size
    have := h x hx
    unfold f
    omega
  have h1 : ∑ x ∈ L \ R, f x ≤ (L \ R).card*d := by
    simpa using sum_le_sum (s := L \ R) hw
  have h2 : ∑ x ∈ R, f x ≤ R.card*r := by
    simpa using sum_le_sum (s := R) (fun x hx => hr _ (hR hx))
  have h3 : ∑ x ∈ S \ L, f x ≤ (S \ L).card*(k+1) := by
    simpa using sum_le_sum (s := S \ L) (fun x hx => hu _ (mem_sdiff.mp hx).1)
  refine arithmetic (h := (S \ L).card) hs hc ?_ hsmall
    (min_le_left r (2*R.card+1)) (min_le_right _ _) ?_ hk
  · have := card_sdiff_add_card_eq_card hl
    have := card_sdiff_add_card_eq_card hR
    omega
  · change I.card*k ≤ ∑ x ∈ S, f x at hinc
    rw [← sum_sdiff hl,← sum_sdiff hR] at hinc
    change I.card*k ≤ _ + _ + _ * d
    omega

open scoped Classical in
/-- The construction stops at the required size. No optimization over
packings and no selection of a particular 2-factor are needed. -/
theorem pack (hs : S.card = k+r) (hc : S.card = I.card+c)
    (hl : L ⊆ S) (hr : ∀ x ∈ L, (I.filter (G.Adj x)).card ≤ r)
    (hu : ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ k+1)
    (hinc : I.card*k ≤ ∑ x ∈ S, (I.filter (G.Adj x)).card)
    (hk : r+2*c+3 ≤ k) (q : ℕ) (hq : c+q+1 ≤ L.card) :
    ∃ R T, Packed G R T ∧ R ⊆ L ∧ T ⊆ I ∧ R.card = q := by
  classical
  induction q with
  | zero => exact ⟨∅,∅,.empty,empty_subset _,empty_subset _,rfl⟩
  | succ q ih =>
    obtain ⟨R,T,p,hR,hT,hcR⟩ := ih (by omega)
    obtain ⟨x,hx,hpair⟩ := pack_step hs hc hl hr hu hinc hk p hR (by
      rw [card_sdiff_of_subset hR]; omega)
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hpair
    obtain ⟨ha',haT⟩ := mem_sdiff.mp ha
    obtain ⟨hb',hbT⟩ := mem_sdiff.mp hb
    obtain ⟨hxL,hxR⟩ := mem_sdiff.mp hx
    exact ⟨_,_,p.add hxR haT hbT hab (mem_filter.mp ha').2 (mem_filter.mp hb').2,
      insert_subset hxL hR,insert_subset (mem_filter.mp ha').1
        (insert_subset (mem_filter.mp hb').1 hT),by rw [card_insert_of_notMem hxR,hcR]⟩

variable [Fintype α] [Nontrivial α]

open scoped Classical in
lemma min_degree (G : SimpleGraph α) (x : α) :
    vertexConnectivity G ≤ (univ.filter (G.Adj x)).card := by
  classical
  let N := univ.filter (G.Adj x)
  by_cases h : ∀ y, y ≠ x → G.Adj x y
  · have he : N = univ.erase x := by
      ext y
      simp only [N,mem_filter,mem_univ,mem_erase,true_and,and_true]
      exact ⟨fun e => e.ne.symm,h y⟩
    change vertexConnectivity G ≤ N.card
    rw [he,card_erase_of_mem (mem_univ _),card_univ]
    exact vertexConnectivity_le_card_sub_one G
  push Not at h
  obtain ⟨y,hne,hna⟩ := h
  apply vertexConnectivity_le_of_not_connected_compl (S := N)
  intro hc
  obtain ⟨p⟩ := hc ⟨x,fun he => (mem_filter.mp he).2.ne rfl⟩
      ⟨y,fun he => hna (mem_filter.mp he).2⟩
  cases p with
  | nil => exact hne rfl
  | @cons _ v _ h _ => exact v.2 (mem_filter.mpr ⟨mem_univ _,h⟩)

/-- Deleting fewer than i-1 points leaves the join connected. -/
private lemma large_join (hconn : G.Connected) (hcov : H ∪ L = univ)
    (hj : ∀ x ∈ H, ∀ v ∈ L, G.Adj x v) (i : ℕ)
    (hα : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ i)
    (hh : i ≤ H.card+1) (hl : i ≤ L.card) : HasHamiltonianPath G := by
  have hi := hl.trans (card_le_univ L)
  have hκ : i-1 ≤ vertexConnectivity G := by
    apply card_le_vertexConnectivity_of_forall_connected (by omega)
    intro S hs
    obtain ⟨x,hx,hxs⟩ := not_subset.mp (show ¬ H ⊆ S from fun h => by
      have := card_le_card h; omega)
    obtain ⟨y,hy,hys⟩ := not_subset.mp (show ¬ L ⊆ S from fun h => by
      have := card_le_card h; omega)
    let D := G.induce ((S : Set α)ᶜ)
    let a : ↥((S : Set α)ᶜ) := ⟨x,hxs⟩
    let b : ↥((S : Set α)ᶜ) := ⟨y,hys⟩
    have reach (v : ↥((S : Set α)ᶜ)) : D.Reachable a v := by
      have hv : v.1 ∈ H ∪ L := hcov.symm ▸ mem_univ _
      rcases mem_union.mp hv with hv | hv
      · exact (show D.Adj a b from hj x hx y hy).reachable.trans
          (show D.Adj v b from hj _ hv _ hy).symm.reachable
      · exact (show D.Adj a v from hj x hx _ hv).reachable
    let : Nonempty ↥((S : Set α)ᶜ) := ⟨a⟩
    exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
  exact chvatal_erdos_traceable G hconn (fun J hJ => by have := hα J hJ; omega)

omit [Nontrivial α] in
open scoped Classical in
private lemma column_bound (hi : G.IsIndepSet (I : Set α)) (hcov : I ∪ S = univ)
    (hd : ∀ x, k ≤ (univ.filter (G.Adj x)).card) (x) (hx : x ∈ I) :
    k ≤ (S.filter (G.Adj x)).card := by
  classical
  apply (hd x).trans
  apply card_le_card
  intro y hy
  have e := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨(mem_union.mp (hcov.symm ▸ mem_univ y : y ∈ I ∪ S)).resolve_left
    fun h => hi hx h e.ne e,e⟩

omit [Nontrivial α] in
open scoped Classical in
private lemma incidences (hi : G.IsIndepSet (I : Set α)) (hcov : I ∪ S = univ)
    (hd : ∀ x, k ≤ (univ.filter (G.Adj x)).card) :
    ∀ F ⊆ I, F.card*k ≤ ∑ x ∈ S, (F.filter (G.Adj x)).card := by
  classical
  intro F hf
  have he : ∑ x ∈ S, (F.filter (G.Adj x)).card =
      ∑ y ∈ F, (S.filter (G.Adj y)).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [adj_comm]
  rw [he]
  simpa using sum_le_sum (s := F) (fun x hx => column_bound hi hcov hd x (hf hx))

omit [Nontrivial α] in
open scoped Classical in
private lemma join_structure (hi : G.IsIndepSet (I : Set α)) (hcov : I ∪ S = univ)
    (hdis : Disjoint I S) (hd : ∀ x, k ≤ (univ.filter (G.Adj x)).card)
    (hmax : ∀ x ∉ I, ∀ y, x ≠ y → ¬ G.Adj x y →
      (I.filter (G.Adj x)).card + (S.filter (G.Adj y)).card ≤ (S.erase y).card)
    (hs : S.card = k+r) (hc : S.card = I.card+c) (hk : r+c ≤ k) :
    ∃ L ⊆ S, (∀ x ∈ L, (I.filter (G.Adj x)).card ≤ r) ∧
      ∀ x ∈ S \ L, ∀ v ∈ I ∪ L, G.Adj x v := by
  classical
  let L := S.filter (fun x => (I.filter (G.Adj x)).card ≤ r)
  refine ⟨L,filter_subset _ _,fun _ h => (mem_filter.mp h).2,?_⟩
  intro x hx
  obtain ⟨hxs,hxl⟩ := mem_sdiff.mp hx
  have hxi := disjoint_right.mp hdis hxs
  have has (y) (hy : y ∈ I) : G.Adj x y := by
    by_contra h
    have h1 := (hmax x hxi y (fun he => hxi (he ▸ hy)) h).trans
      (card_le_card (erase_subset _ _))
    have h2 := column_bound hi hcov hd y hy
    exact hxl (mem_filter.mpr ⟨hxs,by omega⟩)
  intro y hy
  rcases mem_union.mp hy with hy | hy
  · exact has y hy
  by_contra h
  have h1 := hmax x hxi y (fun he => hxl (he ▸ hy)) h
  rw [filter_true_of_mem has,card_erase_of_mem (mem_filter.mp hy).1] at h1
  have h2 := hd y
  rw [← hcov,filter_union,card_union_of_disjoint
    (hdis.mono (filter_subset _ _) (filter_subset _ _))] at h2
  have h3 := (mem_filter.mp hy).2
  have := card_pos.mpr (show S.Nonempty from ⟨x,hxs⟩)
  omega

end IndependentClosure

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

open scoped Classical in
/-- An independent-set degree condition for traceability. Edges in the
complement of I are unrestricted, and I need only be maximum. -/
theorem traceable_of_independent_degree_bounds (G : SimpleGraph α) (hconn : G.Connected)
    {k : ℕ} (hd : ∀ x, k ≤ (univ.filter (G.Adj x)).card)
    (I : Finset α) (hi : G.IsIndepSet (I : Set α))
    (hmax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hu : ∀ x ∉ I, (I.filter (G.Adj x)).card ≤ k+1)
    (hbal : 2*I.card ≤ Fintype.card α)
    (hn : 3*Fintype.card α + 3 ≤ 2*k+5*I.card ∨
      (k+4 ≤ I.card ∧ 2*Fintype.card α + 2 ≤ 3*k + 2*I.card)) : HasHamiltonianPath G := by
  classical
  let S := univ \ I
  have hdis : Disjoint I S := disjoint_sdiff
  have hcov : I ∪ S = univ := union_sdiff_of_subset (subset_univ _)
  have hsum := card_union_of_disjoint hdis
  rw [hcov,card_univ] at hsum
  have hpos : 1 ≤ I.card := by
    let x := Classical.arbitrary α
    have hh := hmax {x} (by
      intro u hu v hv huv
      exact (huv ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim)
    simpa using hh
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  have hks := (IndependentClosure.column_bound hi hcov hd x hx).trans (card_filter_le _ _)
  let r := S.card-k
  let c := S.card-I.card
  have hs : S.card = k+r := by unfold r; omega
  have hc : S.card = I.card+c := by unfold c; omega
  have hk : r+2*c+3 ≤ k ∨ (k+4 ≤ I.card ∧ 2*r+2 ≤ k) := by omega
  by_contra hno
  obtain ⟨D,hgd,hdi,hnoD,hclosed⟩ := IndependentClosure.maximal_extension hno I S hi hcov
  have hD (x) : k ≤ (univ.filter (D.Adj x)).card :=
    (hd x).trans (card_le_card (by intro v hv; exact mem_filter.mpr ⟨(mem_filter.mp hv).1,hgd (mem_filter.mp hv).2⟩))
  obtain ⟨L,hL,hlo,hj⟩ := IndependentClosure.join_structure hdi hcov hdis hD hclosed hs hc
    (by omega)
  let H := S \ L
  have hp : H ∪ (I ∪ L) = univ := by
    rw [union_left_comm,sdiff_union_of_subset hL,hcov]
  have hα (J : Finset α) (h : D.IsIndepSet (J : Set α)) : J.card ≤ I.card :=
    hmax J (fun _ hu _ hv hne e => h hu hv hne (hgd e))
  by_cases hh : I.card ≤ H.card+1
  · exact hnoD (IndependentClosure.large_join (hconn.mono hgd) hp hj I.card hα hh
      (card_le_card subset_union_left))
  have hsum' : H.card + L.card = S.card := card_sdiff_add_card_eq_card hL
  let q := I.card - (H.card+1)
  have hl (x) (hx : x ∈ L) : (I.filter (G.Adj x)).card ≤ r :=
    (card_le_card (by intro v hv; exact mem_filter.mpr ⟨(mem_filter.mp hv).1,hgd (mem_filter.mp hv).2⟩)).trans (hlo x hx)
  have hinc := IndependentClosure.incidences hi hcov hd
  have hupper (u) (hv : u ∈ S) := hu u (disjoint_right.mp hdis hv)
  have hq : c+q+1 ≤ L.card := by unfold q; omega
  obtain ⟨R,T,p,hR,hT,hsize⟩ : ∃ R T, Packed G R T ∧ R ⊆ L ∧ T ⊆ I ∧ R.card = q := by
    rcases hk with hk | ⟨ha,hk⟩
    · exact IndependentClosure.pack hs hc hL hl hupper (hinc I (Subset.refl I)) hk q hq
    · exact IndependentClosure.pack_exchange hs hc hL hl hupper hinc hk ha q hq
  have p' : Packed D R T := by
    clear hR hT hsize
    induction p with
    | empty => exact .empty
    | add _ hx ha hb hab e f ih => exact ih.add hx ha hb hab (hgd e) (hgd f)
  exact hnoD (traceable_of_packed_join hdi hα p' hT hR (hdis.symm.mono_left hL)
    hp hj (by unfold q at *; omega))

/-- A linear order bound using the size of any independent set. -/
theorem wow199_traceable_of_independent_order (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (J : Finset α) (hind : G.IsIndepSet (J : Set α))
    (hn : 3*Fintype.card α + 3 ≤ 2*vertexConnectivity G + 5*J.card ∨
      (vertexConnectivity G + 4 ≤ J.card ∧
        2*Fintype.card α + 2 ≤ 3*vertexConnectivity G + 2*J.card)) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨I,hI,hm⟩ := exists_max_image (univ.filter fun A : Finset α =>
    G.IsIndepSet (A : Set α)) Finset.card ⟨J,mem_filter.mpr ⟨mem_univ _,hind⟩⟩
  have hi := (mem_filter.mp hI).2
  have hmax (A : Finset α) (h : G.IsIndepSet (A : Set α)) :=
    hm A (mem_filter.mpr ⟨mem_univ _,h⟩)
  by_cases hb : 2*I.card ≤ Fintype.card α
  · apply traceable_of_independent_degree_bounds G hconn (IndependentClosure.min_degree G) I hi
      hmax _ hb (by have := hmax J hind; omega)
    intro x _
    have := card_add_one_le_largestInducedTreeSize_of_star x (I.filter (G.Adj x))
      (fun _ hv => (mem_filter.mp hv).2) (hi.mono (filter_subset _ _))
    omega
  · exact wow199_traceable_of_majority_independent G hconn hκ I hi (by omega)

end WOW199
