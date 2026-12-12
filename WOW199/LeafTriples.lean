/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.DuoLinks

/-!
# Changing the third leaf of a spanning tree

A tree with exactly three leaves consists of three nonempty paths
attached to one branch point. With two leaves prescribed, minimize
the first arm. This confines all partners of the second leaf in the
path on the remaining vertices.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {x y z c : α} {A B C P R : List α}

/-- The three prescribed vertices are the tips of the three arms. -/
def LeafTriple (G : SimpleGraph α) (x y z : α) : Prop :=
  ∃ c A B C, ∃ s : ThreeArms G c A B C,
    A.getLast s.ea = x ∧ B.getLast s.eb = y ∧ C.getLast s.ec = z

namespace LeafTriple

theorem swap (h : LeafTriple G x y z) : LeafTriple G y x z := by
  obtain ⟨c,A,B,C,s,rfl,rfl,rfl⟩ := h
  exact ⟨c,B,A,C,s.swap,rfl,rfl,rfl⟩

theorem rotate (h : LeafTriple G x y z) : LeafTriple G y z x := by
  obtain ⟨c,A,B,C,s,rfl,rfl,rfl⟩ := h
  exact ⟨c,B,C,A,s.rotate,rfl,rfl,rfl⟩

/-- Detach the first arm. The complementary path runs from the
third tip to the second, with a contact back to the detached arm. -/
structure Attached (G : SimpleGraph α) (x y : α) (P R : List α) : Prop where
  paths : PathDuo G (x :: P) R
  nonempty : R ≠ []
  last : R.getLast nonempty = y
  contact : ∃ v ∈ R, G.Adj ((x :: P).getLast (List.cons_ne_nil _ _)) v

theorem detach (h : LeafTriple G x y z) :
    ∃ P R, ∃ s : Attached G x y P R, R.head s.nonempty = z := by
  obtain ⟨c,A,B,C,s,rfl,rfl,rfl⟩ := h
  have h1 : A.reverse ≠ [] := by simpa using s.ea
  have h2 : C.reverse ≠ [] := by simpa using s.ec
  have he : A.getLast s.ea :: A.reverse.tail = A.reverse := by
    rw [← List.head_reverse (h := h1),List.cons_head_tail]
  have hr : C.reverse ++ c :: B ≠ [] := by simp
  refine ⟨A.reverse.tail,C.reverse ++ c :: B,⟨?_,hr,?_,?_⟩,?_⟩
  · rw [he]
    have hd : PathDuo G A (C.reverse ++ c :: B) := s.rotate.rotate.duo.swap
    exact ⟨List.isChain_reverse.mpr (hd.first.imp fun _ _ e => e.symm),hd.second,fun v => by
      rw [List.count_reverse,hd.cover]⟩
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact List.getLast_append_of_ne_nil (show [c] ++ B ≠ [] by simp) s.eb
  · refine ⟨c,by simp,?_⟩
    have heq : (A.getLast s.ea :: A.reverse.tail).getLast (List.cons_ne_nil _ _) = A.reverse.getLast h1 := by
      have eq := congrArg List.getLast? he
      rwa [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast h1,Option.some.injEq] at eq
    rw [heq,List.getLast_reverse]
    exact s.adj.symm
  · rw [List.head_append_of_ne_nil h2,List.head_reverse]

theorem pair (h : LeafTriple G x y z) : JoinEnds G x y := by
  obtain ⟨P,R,s,_⟩ := h.detach
  apply s.paths.join_starts
  exact ⟨R.reverse,by simpa using s.nonempty,List.nodup_reverse.mpr s.paths.swap.simple,
    List.isChain_reverse.mpr (s.paths.second.imp fun _ _ e => e.symm),
    fun _ => List.mem_reverse.trans List.mem_toFinset.symm,by rw [List.head_reverse,s.last]⟩

theorem Attached.restore (s : Attached G x y P R) (hn : ¬HasHamiltonianPath G) :
    LeafTriple G x y (R.head s.nonempty) := by
  obtain ⟨v,hv,ev⟩ := s.contact
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hv
  have ha : (x :: P).reverse ≠ [] := by simp
  have hrev := List.isChain_reverse.mpr (s.paths.first.imp fun _ _ e => e.symm)
  have hc : (v :: (x :: P).reverse).IsChain G.Adj := by
    apply List.isChain_cons.mpr
    refine ⟨?_,hrev⟩
    intro a h
    rw [List.head?_eq_some_head ha,List.head_reverse] at h
    exact (Option.mem_some_iff.mp h).symm ▸ ev.symm
  have avoid (h : CycleSplice.starts G (U ++ v :: V).toFinset v) : False := by
    let m := (x :: P).getLast (List.cons_ne_nil _ _)
    have he : m :: (x :: P).reverse.tail = (x :: P).reverse := by
      unfold m
      rw [← List.head_reverse (h := ha),List.cons_head_tail]
    have t : PathDuo G (m :: (x :: P).reverse.tail) (U ++ v :: V) := by
      rw [he]
      exact ⟨hrev,s.paths.second,fun u => by rw [List.count_reverse,s.paths.cover]⟩
    exact (t.join_starts h).missing hn ev
  have hu : U ≠ [] := by
    rintro rfl
    exact avoid ⟨_,s.nonempty,s.paths.swap.simple,s.paths.second,
      fun _ => List.mem_toFinset.symm,rfl⟩
  have hV : V ≠ [] := by
    rintro rfl
    exact avoid ⟨(U ++ [v]).reverse,by simp,List.nodup_reverse.mpr s.paths.swap.simple,
      List.isChain_reverse.mpr (s.paths.second.imp fun _ _ e => e.symm),
      fun _ => List.mem_reverse.trans List.mem_toFinset.symm,by simp⟩
  have hr : (v :: U.reverse).IsChain G.Adj := by
    have h : (U ++ [v]).IsChain G.Adj := by
      have he : ((U ++ [v]) ++ V).IsChain G.Adj := by simpa using s.paths.second
      exact he.left_of_append
    simpa using List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)
  refine ⟨v,(x :: P).reverse,V,U.reverse,⟨ha,hV,by simpa using hu,hc,
    s.paths.second.right_of_append,hr,?_⟩,?_,?_,?_⟩
  · intro w
    have h := s.paths.cover w
    simp only [List.count_append,List.count_cons,List.count_reverse,List.count_nil] at h ⊢
    omega
  · rw [List.getLast_reverse]; rfl
  · have h := s.last
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h
    exact (List.getLast_append_of_ne_nil (show [v] ++ V ≠ [] by simp) hV).symm.trans h
  · rw [List.getLast_reverse,List.head_append_of_ne_nil hu]


theorem Attached.reorder (s : Attached G x y P R)
    (hz : z ∈ Rotation.partners G R.toFinset y) :
    ∃ L, ∃ t : Attached G x y P L, L.head t.nonempty = z ∧ L.Perm R := by
  obtain ⟨_,n,p,rfl⟩ := mem_filter.mp hz
  obtain ⟨L,hl,hd,hc,hm,he,hy⟩ := p.as_list
  have ep : L.Perm R := List.perm_iff_count.mpr fun v => by
    simp only [hd.count,s.paths.swap.simple.count,hm,List.mem_toFinset]
  obtain ⟨v,hv,e⟩ := s.contact
  exact ⟨L,⟨⟨s.paths.first,hc,fun v => by rw [ep.count_eq,s.paths.cover]⟩,
    hl,hy,v,ep.mem_iff.mpr hv,e⟩,he,ep⟩

/-- A contact of the free tip with the other path moves a nonempty
suffix to this path. The cut edge provides the next contact. -/
theorem Attached.shorten (s : Attached G x y P R)
    (hn : ¬HasHamiltonianPath G) {v : α} (e : G.Adj (R.head s.nonempty) v)
    (hv : v ∉ R) : ∃ A L, Attached G x y A L ∧ A.length < P.length := by
  have hvx : v ≠ x := fun eq =>
    (s.restore hn).rotate.rotate.pair.missing hn (eq ▸ e)
  have hm := (s.paths.mem v).resolve_right hv
  obtain ⟨A,B,rfl⟩ := List.append_of_mem ((List.mem_cons.mp hm).resolve_left hvx)
  have ht : ((x :: A) ++ v :: B).IsChain G.Adj := s.paths.first
  have hr : R.reverse ≠ [] := by simpa using s.nonempty
  have hc : (R.reverse ++ v :: B).IsChain G.Adj := by
    apply MinimumCut.append_chain (List.isChain_reverse.mpr
      (s.paths.second.imp fun _ _ f => f.symm)) ht.right_of_append
    intro _ _
    rw [List.getLast_reverse]
    exact e
  have hs : PathDuo G (x :: A) (R.reverse ++ v :: B).reverse := by
    refine ⟨ht.left_of_append,List.isChain_reverse.mpr (hc.imp fun _ _ f => f.symm),fun w => ?_⟩
    have hh := s.paths.cover w
    rw [← List.cons_append,List.count_append] at hh
    rw [List.count_reverse,List.count_append,List.count_reverse]
    omega
  refine ⟨A,_,⟨hs,by simp,?_,v,by simp,?_⟩,by simp⟩
  · rw [List.getLast_reverse,List.head_append_of_ne_nil hr,List.head_reverse,s.last]
  · apply (List.isChain_append.mp ht).2.2
    · exact List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
    · simp

theorem confined (h : LeafTriple G x y z) (hn : ¬HasHamiltonianPath G) :
    ∃ P R, Attached G x y P R ∧
      ∀ u ∈ Rotation.partners G R.toFinset y, ∀ v, G.Adj u v → v ∈ R.toFinset := by
  let F := fun n => ∃ P R, Attached G x y P R ∧ P.length = n
  obtain ⟨P,R,s,_⟩ := h.detach
  have hf : ∃ n, F n := ⟨_,P,R,s,rfl⟩
  obtain ⟨A,B,t,he⟩ := Nat.find_spec hf
  refine ⟨A,B,t,fun u hu v e => ?_⟩
  by_contra hv
  obtain ⟨L,s',hh,hp⟩ := t.reorder hu
  rw [← hh] at e
  obtain ⟨D,E,d,hl⟩ := s'.shorten hn e (fun h => hv (List.mem_toFinset.mpr (hp.mem_iff.mp h)))
  exact Nat.find_min hf (hl.trans_eq he) ⟨D,E,d,rfl⟩

variable [Fintype α] [Nontrivial α]

/-- The two specified leaves stay fixed. A single choice of the first
arm works for at least k + 1 different third leaves. -/
theorem alternatives (h : LeafTriple G x y z) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 3 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) :
    ∃ S : Finset α, vertexConnectivity G + 1 ≤ S.card ∧
      (∀ u ∈ S, LeafTriple G x y u) ∧
      vertexConnectivity G + S.card + 1 ≤ Fintype.card α := by
  obtain ⟨P,R,s,hf⟩ := h.confined hn
  let S := Rotation.partners G R.toFinset y
  have sub : S ⊆ R.toFinset := filter_subset _ _
  have out : x ∉ R.toFinset := disjoint_left.mp s.paths.disjoint (by simp)
  have leaf (u) (hu : u ∈ S) : LeafTriple G x y u := by
    obtain ⟨L,t,rfl,_⟩ := s.reorder hu
    exact t.restore hn
  have hy : y ∉ S := fun hu => (leaf _ hu).rotate.pair.ne rfl
  have st : CycleSplice.starts G R.toFinset y :=
    ⟨R.reverse,by simpa using s.nonempty,List.nodup_reverse.mpr s.paths.swap.simple,
      List.isChain_reverse.mpr (s.paths.second.imp fun _ _ e => e.symm),
      fun _ => List.mem_reverse.trans List.mem_toFinset.symm,by rw [List.head_reverse,s.last]⟩
  obtain ⟨n,⟨p⟩⟩ := Rotation.of_start st
  have hp (q : Rotation.Path G R.toFinset y n) : q.v 0 ∈ S :=
    mem_filter.mpr ⟨q.mem _ (Nat.zero_le _),n,q,rfl⟩
  have hs : vertexConnectivity G + 1 ≤ S.card := by
    by_contra! hh
    have t : Rotation.Tight G R.toFinset y n (vertexConnectivity G) S :=
      ⟨hk,by omega,hp,sub,hy,hf,fun u _ => IndependentClosure.min_degree G u⟩
    exact t.contradiction p ⟨_,out⟩ hc ht hn
  refine ⟨S,hs,leaf,?_⟩
  have h1 := CycleSplice.cut (G := G) ⟨_,hp p⟩ sub ⟨x,out⟩ hf
  have h2 := card_sdiff_add_card_eq_card sub
  have h3 : R.toFinset.card < Fintype.card α := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _,fun h => out (h (mem_univ _))⟩
  omega

end LeafTriple
end WOW199
