/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.JoinBound

/-!
# A strict inequality for closure relative to an independent set

If one end of a missing edge sees an entire independent set I, the
opposite end has an extra missing neighbor among vertices outside I
when there are at most 2κ of them.
-/

@[expose] public section
namespace WOW199.IndependentClosure
open Finset SimpleGraph CycleSplice
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {I S : Finset α} {x y : α}

/-- If a path between x and a member of I has a traceable complement,
it can be closed at x. The possible endpoints of the other path and
the neighbors of that member of I must be disjoint subsets of S. -/
theorem closed_side {L R : List α} (hl : L ≠ []) (hr : R ≠ [])
    (hc : L.IsChain G.Adj) (hd : R.IsChain G.Adj)
    (hn : (L ++ R).Nodup) (hm : ∀ v, v ∈ L ++ R)
    (hi : G.IsIndepSet (I : Set α)) (hcov : I ∪ S = univ)
    (ha : L.head hl ∈ I) (hx : ∀ i ∈ I, G.Adj (L.getLast hl) i)
    (hno : ¬HasHamiltonianPath G) :
    2 * vertexConnectivity G + 1 ≤ S.card := by
  let A := L.toFinset
  let B := R.toFinset
  let E := B.filter (starts G B)
  have he (u : α) : u ∈ E ↔ starts G B u :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨CycleSplice.mem h,h⟩⟩
  have hey : R.head hr ∈ E := (he _).mpr
    ⟨R,hr,(List.nodup_append.mp hn).2.1,hd,fun _ => List.mem_toFinset.symm,rfl⟩
  have hab : Disjoint A B := disjoint_left.mpr fun _ hu hv =>
    (List.nodup_append.mp hn).2.2 _ (List.mem_toFinset.mp hu) _ (List.mem_toFinset.mp hv) rfl
  have hAB (u : α) : u ∈ A ∨ u ∈ B := by simpa [A,B] using hm u
  have hA : ∀ v ∈ A, starts G A v :=
    start_any hl (List.nodup_append.mp hn).1 hc (fun _ => List.mem_toFinset.symm)
      (hx _ ha).symm
  have hnb (u) (hu : u ∈ E) (v) (e : G.Adj u v) : v ∈ B := by
    by_contra hv
    obtain ⟨P,hp,hpn,hpc,hpm,hpu⟩ := (he u).mp hu
    obtain ⟨Q,hq,hqn,hqc,hqm,hqv⟩ := hA v ((hAB v).resolve_right hv)
    apply hno
    apply hasHamiltonianPath_of_chain (P.reverse ++ Q)
    · apply List.nodup_append.mpr
      refine ⟨List.nodup_reverse.mpr hpn,hqn,?_⟩
      intro i hi j hj hij
      subst j
      exact disjoint_left.mp hab ((hqm i).mp hj) ((hpm i).mp (List.mem_reverse.mp hi))
    · apply MinimumCut.append_chain (List.isChain_reverse.mpr (hpc.imp fun _ _ h => h.symm)) hqc
      intro _ _
      rw [List.getLast_reverse,hpu,hqv]
      exact e
    · intro w
      rw [List.mem_append,List.mem_reverse,hpm,hqm,or_comm]
      exact hAB w
  have out (u : α) (hu : u ∈ E) (v) (hv : v ∈ L) : ¬G.Adj u v :=
    fun e => disjoint_left.mp hab (List.mem_toFinset.mpr hv) (hnb u hu v e)
  have hes : E ⊆ S := fun v hv => (mem_union.mp
    (hcov.symm ▸ mem_univ v : v ∈ I ∪ S)).resolve_left fun h =>
      out v hv _ (List.getLast_mem hl) (hx v h).symm
  let N := univ.filter (G.Adj (L.head hl))
  have hns : N ⊆ S := fun v hv => (mem_union.mp
    (hcov.symm ▸ mem_univ v : v ∈ I ∪ S)).resolve_left fun h =>
      hi ha h (mem_filter.mp hv).2.ne (mem_filter.mp hv).2
  have hen : Disjoint E N := disjoint_left.mpr fun u hu hv =>
    out u hu _ (List.head_mem hl) (mem_filter.mp hv).2.symm
  have ht := card_le_card (union_subset hes hns)
  rw [card_union_of_disjoint hen] at ht
  have hk : vertexConnectivity G ≤ N.card := min_degree G _
  by_cases h0 : vertexConnectivity G = 0
  · have := card_pos.mpr (show E.Nonempty from ⟨_,hey⟩)
    omega
  have hout : ∃ v, v ∉ B := ⟨_,disjoint_left.mp hab (List.mem_toFinset.mpr (List.head_mem hl))⟩
  have hne : E ≠ B := by
    intro h
    have hh := cut (G := G) (show E.Nonempty from ⟨_,hey⟩) (filter_subset _ _) hout hnb
    rw [h,Finset.sdiff_self,card_empty] at hh
    omega
  have hh := (endpoints E he hne hout hnb _ hey).trans (card_filter_le _ _)
  rw [card_erase_of_mem hey] at hh
  omega

/-- A missing edge from a vertex complete to I leaves a deficit
of at least two in the complement of I. -/
theorem strict_sum (hno : ¬ HasHamiltonianPath G)
    (hyes : HasHamiltonianPath (G ⊔ edge x y)) (hi : G.IsIndepSet (I : Set α))
    (hcov : I ∪ S = univ) (hx : ∀ a ∈ I, G.Adj x a) (hy : y ∈ S)
    (hs : S.card ≤ 2 * vertexConnectivity G) :
    I.card + (S.filter (G.Adj y)).card + 2 ≤ S.card := by
  obtain ⟨L,R,hl,hr,hx',hy',hc,hd,hn,hm⟩ := open_edge hno hyes
  have hz : L.head hl ∈ S := (mem_union.mp
    (hcov.symm ▸ mem_univ (L.head hl) : L.head hl ∈ I ∪ S)).resolve_left fun h => by
      have := closed_side hl hr hc hd hn hm hi hcov h (by rw [hx']; exact hx) hno
      omega
  have hne : L.head hl ≠ y := by
    rw [← hy']
    exact (List.nodup_append.mp hn).2.2 _ (List.head_mem hl) _ (List.head_mem hr)
  have h := split_sum hno hl hr hx' hy' hc hd hn hm I S hi hcov
  have hmem := mem_erase.mpr ⟨hne,hz⟩
  rw [filter_true_of_mem hx,card_erase_of_mem hmem,card_erase_of_mem hy] at h
  have := card_pos.mpr (show (S.erase y).Nonempty from ⟨_,hmem⟩)
  rw [card_erase_of_mem hy] at this
  omega


/-- A vertex of S whose missing edges to I pass the degree-sum test. -/
def row (G : SimpleGraph α) (I S : Finset α) (x : α) : Prop :=
  x ∈ S ∧ ∀ a ∈ I, ¬G.Adj x a →
    S.card < (I.filter (G.Adj x)).card + (S.filter (G.Adj a)).card

/-- After completing a row to I, these vertices can be reached as well. -/
def target (G : SimpleGraph α) (I S : Finset α) (y : α) : Prop :=
  y ∈ I ∨ y ∈ S ∧
    (S.card ≤ I.card + (S.filter (G.Adj y)).card ∨
      (S.card ≤ 2 * vertexConnectivity G ∧ S.card ≤ I.card + (S.filter (G.Adj y)).card + 1))

theorem close_rows (hi : G.IsIndepSet (I : Set α)) (hcov : I ∪ S = univ)
    (hdis : Disjoint I S) (hn : ¬HasHamiltonianPath G) :
    ∃ D : SimpleGraph α, G ≤ D ∧ D.IsIndepSet (I : Set α) ∧ ¬HasHamiltonianPath D ∧
      ∀ x, row G I S x → ∀ y, target G I S y → x ≠ y → D.Adj x y := by
  obtain ⟨D,hle,hI,hno,hadd⟩ := maximal_edges hn I hi
  have mono (T : Finset α) (v : α) :
      (T.filter (G.Adj v)).card ≤ (T.filter (D.Adj v)).card :=
    card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,hle (mem_filter.mp h).2⟩
  refine ⟨D,hle,hI,hno,fun u hu v hv hne => ?_⟩
  have nui : u ∉ I := disjoint_right.mp hdis hu.1
  have join (a : α) (ha : a ∈ I) : D.Adj u a := by
    by_contra h
    have ha' := hu.2 a ha (fun e => h (hle e))
    have hb := (degree_sum hno (hadd u nui a (by rintro rfl; contradiction) h)
      I S hI hcov).trans (card_le_card (erase_subset _ _))
    have := mono I u
    have := mono S a
    omega
  rcases hv with hv | ⟨hv,h⟩
  · exact join v hv
  by_contra hnv
  have hp := hadd u nui v hne hnv
  have := mono S v
  rcases h with h | ⟨hs,h⟩
  · have hb := degree_sum hno hp I S hI hcov
    rw [filter_true_of_mem join,card_erase_of_mem hv] at hb
    have := card_pos.mpr (show S.Nonempty from ⟨v,hv⟩)
    omega
  · have := strict_sum hno hp hI hcov join hv (hs.trans (Nat.mul_le_mul_left _
      (vertexConnectivity_mono hle)))
    omega

/-- A spanning path may use all prescribed edges simultaneously, in
either orientation. -/
theorem traceable_of_rows (hi : G.IsIndepSet (I : Set α)) (hcov : I ∪ S = univ)
    (hdis : Disjoint I S) (P : List α) (hd : P.Nodup) (hm : ∀ v, v ∈ P)
    (hc : P.IsChain fun x y => G.Adj x y ∨ (row G I S x ∧ target G I S y) ∨
        (row G I S y ∧ target G I S x)) : HasHamiltonianPath G := by
  by_contra hn
  obtain ⟨D,hle,_,hno,h⟩ := close_rows hi hcov hdis hn
  apply hno
  refine hasHamiltonianPath_of_chain P hd (List.isChain_iff_getElem.mpr ?_) hm
  intro i hlen
  have hne : P[i] ≠ P[i+1] := by
    intro e
    have := hd.getElem_inj_iff.mp e
    omega
  rcases List.isChain_iff_getElem.mp hc i hlen with e | ⟨hr,ht⟩ | ⟨hr,ht⟩
  · exact hle e
  · exact h _ hr _ ht hne
  · exact (h _ hr _ ht (Ne.symm hne)).symm

end WOW199.IndependentClosure
