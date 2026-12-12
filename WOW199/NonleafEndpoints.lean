/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.LeafDeletion

/-!
# Two paths when an endpoint cannot be a leaf

The complementary path has no possible endpoint with an outside
neighbor. The same holds on the first side when the specified end
is kept fixed.
-/

@[expose] public section
namespace WOW199.Nonleaf
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {x y : α} {P Q : List α}

theorem confined (s : PathDuo G (x :: P) Q) (hn : ¬HasHamiltonianPath G)
    (hx : x ∉ leafSet G) {u v : α} (hu : CycleSplice.starts G Q.toFinset u)
    (e : G.Adj u v) : v ∈ Q.toFinset := by
  by_contra he
  have hv := (s.mem v).resolve_right (fun h => he (List.mem_toFinset.mpr h))
  obtain ⟨R,hr,hd,hc,hm,rfl⟩ := hu
  have hp : R.Perm Q := List.perm_iff_count.mpr fun y => by
    simp only [hd.count,s.swap.simple.count,hm,List.mem_toFinset]
  have hq : R.reverse ≠ [] := by simpa using hr
  let L := R.reverse.tail
  have hL : R.getLast hr :: L = R.reverse := by
    unfold L
    rw [← List.head_reverse (h := hq),List.cons_head_tail]
  have t : LeafTriple.Attached G (R.getLast hr) x L (x :: P).reverse := by
    refine ⟨?_,by simp,by rw [List.getLast_reverse]; rfl,v,List.mem_reverse.mpr hv,?_⟩
    · rw [hL]
      refine ⟨List.isChain_reverse.mpr (hc.imp fun _ _ e => e.symm),
        List.isChain_reverse.mpr (s.first.imp fun _ _ e => e.symm),fun y => ?_⟩
      rw [List.count_reverse,List.count_reverse,hp.count_eq,s.swap.cover]
    · have heq := congrArg List.getLast? hL
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast hq,Option.some.injEq,List.getLast_reverse] at heq
      rwa [heq]
  exact hx (t.restore hn).rotate.mem

theorem other [Nontrivial α] (s : PathDuo G (x :: P) Q) (hn : ¬HasHamiltonianPath G)
    (hx : x ∉ leafSet G) (hk : 4 ≤ vertexConnectivity G) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    pathOrderBound (vertexConnectivity G) ≤ Q.length := by
  let S := Q.toFinset.filter (CycleSplice.starts G Q.toFinset)
  have he (u) : u ∈ S ↔ CycleSplice.starts G Q.toFinset u :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨CycleSplice.mem h,h⟩⟩
  have hne : S.Nonempty := ⟨_,(he _).mpr ⟨Q,s.nonempty hn,s.swap.simple,s.second,
    fun v => List.mem_toFinset.symm,rfl⟩⟩
  have out : ∃ v, v ∉ Q.toFinset :=
    ⟨x,Finset.disjoint_left.mp s.disjoint (by simp)⟩
  rw [← List.toFinset_card_of_nodup s.swap.simple]
  exact Rotation.confined_length hc ht hk
    hn he hne out (fun u hu v e => confined s hn hx ((he _).mp hu) e)

theorem both [Nontrivial α] (hk : 4 ≤ vertexConnectivity G) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hn : ¬HasHamiltonianPath G)
    (hx : x ∉ leafSet G) (hy : y ∉ leafSet G) (hp : HasHamiltonianPath (G ⊔ edge x y)) :
    2 * pathOrderBound (vertexConnectivity G) ≤ Fintype.card α := by
  obtain ⟨P,Q,s⟩ := (JoinEnds.iff_edge hn).mpr hp
  have := other s hn hx hk hc ht
  have := other s.swap hn hy hk hc ht
  have := s.order
  omega

theorem partners (s : PathDuo G (x :: P) Q) (hn : ¬HasHamiltonianPath G)
    (hx : x ∉ leafSet G) {u v : α} (hu : u ∈ Rotation.partners G (x :: P).toFinset x)
    (e : G.Adj u v) : v ∈ (x :: P).toFinset := by
  by_contra he
  let : Nonempty α := ⟨x⟩
  have hv := (s.mem v).resolve_left (fun h => he (List.mem_toFinset.mpr h))
  obtain ⟨_,n,p,rfl⟩ := mem_filter.mp hu
  obtain ⟨L,hl,hd,hc,hm,eh,el⟩ := p.as_list
  have hp : L.Perm (x :: P) := List.perm_iff_count.mpr fun y => by
    simp only [hd.count,s.simple.count,hm,List.mem_toFinset]
  have hr : L.reverse ≠ [] := by simpa using hl
  have hh : x :: L.reverse.tail = L.reverse := by
    rw [← el,← List.head_reverse (h := hr),List.cons_head_tail]
  have t : LeafTriple.Attached G x (Q.getLast (s.nonempty hn)) L.reverse.tail Q := by
    refine ⟨?_,s.nonempty hn,rfl,v,hv,?_⟩
    · rw [hh]
      exact ⟨List.isChain_reverse.mpr (hc.imp fun _ _ f => f.symm),s.second,fun y => by
        rw [List.count_reverse,hp.count_eq,s.cover]⟩
    · have heq := congrArg List.getLast? hh
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast hr,Option.some.injEq,List.getLast_reverse,eh] at heq
      rwa [heq]
  exact hx (t.restore hn).mem

theorem own [Nontrivial α] (s : PathDuo G (x :: P) Q) (hn : ¬HasHamiltonianPath G)
    (hx : x ∉ leafSet G) (hk : 3 ≤ vertexConnectivity G) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    2 * vertexConnectivity G + 1 ≤ (x :: P).length := by
  let B := (x :: P).toFinset
  let S := Rotation.partners G B x
  have hsub : S ⊆ B := filter_subset _ _
  have out : ∃ v, v ∉ B := ⟨_,Finset.disjoint_left.mp s.disjoint.symm
    (List.mem_toFinset.mpr (List.head_mem (s.nonempty hn)))⟩
  have hnb (u) (hu : u ∈ S) (v) (e : G.Adj u v) : v ∈ B := partners s hn hx hu e
  have st : CycleSplice.starts G B x := ⟨_,List.cons_ne_nil _ _,s.simple,s.first,
    fun _ => List.mem_toFinset.symm,rfl⟩
  obtain ⟨n,⟨p⟩⟩ := Rotation.of_start st
  have hp (q : Rotation.Path G B x n) : q.v 0 ∈ S :=
    mem_filter.mpr ⟨q.mem _ (Nat.zero_le _),n,q,rfl⟩
  have h1 := CycleSplice.cut (G := G) ⟨_,hp p⟩ hsub out hnb
  have h2 := card_sdiff_add_card_eq_card hsub
  have h3 : B.card = (x :: P).length := List.toFinset_card_of_nodup s.simple
  have h4 : x ∉ S := by
    intro h
    obtain ⟨_,m,q,he⟩ := mem_filter.mp h
    have h0 := q.inj (Nat.zero_le _) le_rfl (he.trans q.last.symm)
    have hb : B ⊆ {x} := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := q.onto v hv
      rw [show i = 0 by omega]
      exact mem_singleton.mpr he
    have : B.card ≤ 1 := (card_le_card hb).trans_eq (card_singleton x)
    omega
  by_contra! hlow
  have t : Rotation.Tight G B x n (vertexConnectivity G) S :=
    ⟨hk,by omega,hp,hsub,h4,hnb,fun u _ => IndependentClosure.min_degree G u⟩
  exact t.contradiction p out hc ht hn

theorem order [Nontrivial α] (hk : 4 ≤ vertexConnectivity G) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hn : ¬HasHamiltonianPath G)
    (hx : x ∉ leafSet G) (he : DuoEnd G x) :
    2 * vertexConnectivity G + 1 + pathOrderBound (vertexConnectivity G) ≤ Fintype.card α := by
  obtain ⟨P,Q,s⟩ := he
  exact (Nat.add_le_add (own s hn hx (by omega) hc ht) (other s hn hx hk hc ht)).trans_eq s.order

end WOW199.Nonleaf
