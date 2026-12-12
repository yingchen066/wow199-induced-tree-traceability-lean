/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EdgeSaturation
public import WOW199.DuoEndpoints

/-!
# Missing edges that join two paths

Fix one specified endpoint and minimize the order of its path. The
other path has all of its possible endpoints confined, and each of
them supplies a distinct missing edge giving a spanning path.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {x y : α} {P Q : List α}

def JoinEnds (G : SimpleGraph α) (x y : α) : Prop :=
  ∃ P Q, PathDuo G (x :: P) (y :: Q)

theorem JoinEnds.flip (h : JoinEnds G x y) : JoinEnds G y x := by
  obtain ⟨P,Q,s⟩ := h
  exact ⟨Q,P,s.swap⟩

theorem JoinEnds.first (h : JoinEnds G x y) : DuoEnd G x := by
  obtain ⟨P,Q,s⟩ := h
  exact ⟨P,_,s⟩

theorem JoinEnds.ne (h : JoinEnds G x y) : x ≠ y := by
  obtain ⟨P,Q,s⟩ := h
  rintro rfl
  exact disjoint_left.mp s.disjoint (by simp) (by simp : x ∈ (x :: Q).toFinset)

theorem JoinEnds.path (h : JoinEnds G x y) : HasHamiltonianPath (G ⊔ edge x y) := by
  have hxy := h.ne
  obtain ⟨P,Q,s⟩ := h
  let L := (x :: P).reverse ++ y :: Q
  have cnt (v : α) : L.count v = 1 := by
    unfold L
    rw [List.count_append,List.count_reverse,s.cover]
  let : Nonempty α := ⟨x⟩
  refine hasHamiltonianPath_of_chain L (List.nodup_iff_count_le_one.mpr (fun v => (cnt v).le)) ?_
    (fun v => List.count_pos_iff.mp (by rw [cnt]; decide))
  apply MinimumCut.append_chain
    (List.isChain_reverse.mpr (s.first.imp (fun _ _ e => (sup_adj _ _ _ _).mpr (.inl e.symm))))
    (s.second.imp (fun _ _ e => (sup_adj _ _ _ _).mpr (.inl e)))
  intro _ _
  rw [List.getLast_reverse]
  exact (sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,hxy⟩))

theorem JoinEnds.iff_edge (hn : ¬HasHamiltonianPath G) :
    JoinEnds G x y ↔ HasHamiltonianPath (G ⊔ edge x y) := by
  refine ⟨JoinEnds.path,fun hp => ?_⟩
  let : Nonempty α := ⟨x⟩
  obtain ⟨A,B,ha,hb,he,hf,hA,hB,hd,hm⟩ := IndependentClosure.open_edge hn hp
  have har : A.reverse ≠ [] := by simpa using ha
  have h1 : A.reverse = x :: A.reverse.tail := by
    rw [← he,← List.head_reverse (h := har),List.cons_head_tail]
  have h2 : B = y :: B.tail := by rw [← hf,List.cons_head_tail]
  refine ⟨A.reverse.tail,B.tail,?_⟩
  rw [← h1,← h2]
  exact ⟨List.isChain_reverse.mpr (hA.imp fun _ _ e => e.symm),hB,fun v => by
    rw [List.count_reverse,← List.count_append,hd.count,ite_eq_left (hm v)]⟩

theorem JoinEnds.missing (h : JoinEnds G x y) (hn : ¬HasHamiltonianPath G) : ¬G.Adj x y := by
  intro e
  have he : G ⊔ edge x y = G := sup_eq_left.mpr (fun _ _ f => by
    rcases ((edge_adj _ _ _ _).mp f).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    · exact e.symm)
  exact hn (he ▸ h.path)

theorem PathDuo.join_starts (s : PathDuo G (x :: P) Q)
    (hu : CycleSplice.starts G Q.toFinset y) : JoinEnds G x y := by
  obtain ⟨R,hr,hn,hc,hm,rfl⟩ := hu
  have hp : R.Perm Q := List.perm_iff_count.mpr fun v => by
    simp only [hn.count,s.swap.simple.count,hm,List.mem_toFinset]
  refine ⟨P,R.tail,?_⟩
  rw [List.cons_head_tail]
  exact ⟨s.first,hc,fun v => by rw [hp.count_eq,s.cover]⟩

theorem DuoEnd.confined (hx : DuoEnd G x) (hn : ¬HasHamiltonianPath G) :
    ∃ P Q, PathDuo G (x :: P) Q ∧
      ∀ u, CycleSplice.starts G Q.toFinset u → ∀ v, G.Adj u v → v ∈ Q.toFinset := by
  let F := fun n => ∃ P Q, PathDuo G (x :: P) Q ∧ P.length = n
  have h : ∃ n, F n := by
    obtain ⟨P,Q,s⟩ := hx
    exact ⟨_,P,Q,s,rfl⟩
  obtain ⟨P,Q,s,he⟩ := Nat.find_spec h
  refine ⟨P,Q,s,fun u hu v e => ?_⟩
  by_contra hv
  have hmem := (s.mem v).resolve_right (fun h => hv (List.mem_toFinset.mpr h))
  have hvx : v ≠ x := fun eq => (s.join_starts hu).missing hn (eq ▸ e.symm)
  obtain ⟨A,B,rfl⟩ := List.append_of_mem ((List.mem_cons.mp hmem).resolve_left hvx)
  obtain ⟨R,hr,hd,hc,hm,rfl⟩ := hu
  have hp : R.Perm Q := List.perm_iff_count.mpr fun y => by
    simp only [hd.count,s.swap.simple.count,hm,List.mem_toFinset]
  have hs : PathDuo G (x :: A) (R.reverse ++ v :: B) := by
    have hch : ((x :: A) ++ v :: B).IsChain G.Adj := s.first
    refine ⟨hch.left_of_append,?_,fun y => ?_⟩
    · apply MinimumCut.append_chain (List.isChain_reverse.mpr (hc.imp fun _ _ e => e.symm))
        hch.right_of_append
      intro _ _
      rw [List.getLast_reverse]
      exact e
    · have hh := s.cover y
      rw [← List.cons_append,List.count_append] at hh
      rw [List.count_append,List.count_reverse,hp.count_eq]
      omega
  exact Nat.find_min h (show A.length < Nat.find h by rw [← he]; simp) ⟨A,_,hs,rfl⟩

variable [Fintype α] [Nontrivial α]

/-- All witnesses are endpoints of the same complementary path, up
to reordering. Even after fixing one, at least k + 1 others avoid it. -/
theorem DuoEnd.many (hx : DuoEnd G x) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 3 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) :
    ∃ S : Finset α, vertexConnectivity G + 2 ≤ S.card ∧
      (∀ y ∈ S, JoinEnds G x y) ∧
      ∀ y ∈ S, (S.filter (G.Adj y)).card + vertexConnectivity G + 2 ≤ S.card := by
  obtain ⟨P,Q,s,hf⟩ := hx.confined hn
  let S := Q.toFinset.filter (CycleSplice.starts G Q.toFinset)
  have he (u) : u ∈ S ↔ CycleSplice.starts G Q.toFinset u :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨CycleSplice.mem h,h⟩⟩
  have hne : S.Nonempty := ⟨_,(he _).mpr ⟨Q,s.nonempty hn,s.swap.simple,s.second,
    fun v => List.mem_toFinset.symm,rfl⟩⟩
  have out : ∃ v, v ∉ Q.toFinset :=
    ⟨x,disjoint_left.mp s.disjoint (by simp)⟩
  have hb : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ Q.toFinset :=
    fun u hu => hf u ((he _).mp hu)
  obtain ⟨h1,h2,_⟩ := Rotation.confined hc ht hk hn he hne out hb
  have hsub : S ⊂ Q.toFinset := by
    refine ⟨filter_subset _ _,fun h => ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at h2
    omega
  exact ⟨S,h1,fun y hy => s.join_starts ((he _).mp hy),
    Rotation.endpoint_degree_le hc ht hk hn he hsub out hb⟩

end WOW199
