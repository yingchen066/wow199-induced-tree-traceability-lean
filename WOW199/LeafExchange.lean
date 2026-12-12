/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.LeafSet

/-!
# Replacing one incidence of a possible leaf

Given a path missing s, use two contacts with s and cut the path
immediately after the first one. This exposes a second possible
leaf at that contact. A double visit gives the same conclusion even
when its middle path has more than one vertex.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {x s y : α} {L R : List α}

namespace TraceableWithout

theorem next_leaf (hn : ¬HasHamiltonianPath G) (e : G.Adj x s)
    (h : PathDuo G [s] (L ++ x :: R)) (hy : y ∈ R) (ey : G.Adj s y) :
    ∃ u ∈ R, u ∈ leafSet G ∧ G.Adj x u := by
  have hr : R ≠ [] := List.ne_nil_of_mem hy
  have hlast : (L ++ [x,s]).getLast (by simp) = s := by simp
  have hleft : L ++ [x,s] ≠ [] := by simp
  have hq : ((L ++ [x]) ++ R).IsChain G.Adj := by simpa using h.second
  have hd : PathDuo G (L ++ [x,s]) R := by
    refine ⟨?_,hq.right_of_append,fun v => ?_⟩
    · have hh := MinimumCut.append_chain (R := [s]) hq.left_of_append
        (List.IsChain.singleton _) (fun _ _ => by simpa using e)
      simpa using hh
    · have he := h.cover v
      simp only [List.count_append,List.count_cons,List.count_nil] at he ⊢
      omega
  obtain ⟨a,A,hA⟩ := List.exists_cons_of_ne_nil hleft
  rw [hA] at hd
  have hl : (a :: A).getLast (List.cons_ne_nil _ _) = s := by
    have h' := congrArg List.getLast? hA
    rw [List.getLast?_eq_some_getLast hleft,List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
      Option.some.injEq,hlast] at h'
    exact h'.symm
  have ht : LeafTriple.Attached G a (R.getLast hr) A R :=
    ⟨hd,hr,rfl,y,hy,by rw [hl]; exact ey⟩
  refine ⟨R.head hr,List.head_mem hr,(ht.restore hn).rotate.rotate.mem,?_⟩
  apply (List.isChain_cons.mp h.second.right_of_append).1
  exact List.head?_eq_some_head hr

theorem other_leaf (ho : TraceableWithout G s) (hn : ¬HasHamiltonianPath G)
    (e : G.Adj x s) (ey : G.Adj s y) (hne : x ≠ y) :
    ∃ u ∈ leafSet G, G.Adj x u ∧ u ≠ s := by
  obtain ⟨P,hd,hc,hm⟩ := ho
  obtain ⟨L,R,rfl⟩ := List.append_of_mem ((hm x).mpr e.ne)
  have h : PathDuo G [s] (L ++ x :: R) := by
    refine ⟨List.IsChain.singleton _,hc,fun v => ?_⟩
    by_cases hv : v = s
    · simp [hv,hd.count,hm]
    · rw [List.count_cons_of_ne (Ne.symm hv),List.count_nil,hd.count,ite_eq_left ((hm v).mpr hv)]
  rcases List.mem_append.mp ((hm y).mpr ey.ne.symm) with hy|hy
  · have hr : PathDuo G [s] (R.reverse ++ x :: L.reverse) := by
      have hp : PathDuo G [s] (L ++ x :: R).reverse :=
        ⟨h.first,List.isChain_reverse.mpr (hc.imp fun _ _ f => f.symm),
          fun v => by rw [List.count_reverse,h.cover]⟩
      simpa using hp
    obtain ⟨u,hu,hl,ea⟩ := next_leaf hn e hr (List.mem_reverse.mpr hy) ey
    exact ⟨u,hl,ea,(hm u).mp (List.mem_append_left _ (List.mem_reverse.mp hu))⟩
  · obtain ⟨u,hu,hl,ea⟩ := next_leaf hn e h ((List.mem_cons.mp hy).resolve_left hne.symm) ey
    exact ⟨u,hl,ea,(hm u).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hu))⟩

end TraceableWithout


variable [Nontrivial α]

lemma two_neighbors_of_connectivity (hk : 2 ≤ vertexConnectivity G) (s x : α) :
    ∃ y, G.Adj s y ∧ x ≠ y := by
  by_contra! hn
  have hsub : univ.filter (G.Adj s) ⊆ ({x} : Finset α) :=
    fun y hy => mem_singleton.mpr (hn y (mem_filter.mp hy).2).symm
  have h := hk.trans ((IndependentClosure.min_degree G s).trans (card_le_card hsub))
  rw [card_singleton] at h
  omega

theorem HasDoubleVisits.two_leaves (h : HasDoubleVisits G) (hn : ¬HasHamiltonianPath G)
    (hk : 2 ≤ vertexConnectivity G) (hx : ¬G.IsClique {v | G.Adj x v}) :
    ∃ a ∈ leafSet G, ∃ b ∈ leafSet G, a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
  obtain ⟨L,hc,hm⟩ := h x hx
  obtain ⟨A,B,C,t,hb⟩ := ThreeArms.of_double hn hc hm
  have hl : B.getLast t.eb ∈ leafSet G :=
    mem_leafSet.mpr ⟨_,_,_,_,_,_,t.swap,rfl,rfl,rfl⟩
  by_cases hs : ∃ b, B = [b]
  · obtain ⟨b,rfl⟩ := hs
    obtain ⟨y,ey,ne⟩ := two_neighbors_of_connectivity hk b x
    have ho : TraceableWithout G b := t.singleton_middle
    obtain ⟨u,hu,eu,neu⟩ := ho.other_leaf hn t.rotate.adj ey ne
    exact ⟨u,hu,b,hl,neu,eu,t.rotate.adj⟩
  have h1 := (t.swap.turn hb).adj
  have h2 : B.reverse.getLast (t.swap.turn hb).ea ∈ leafSet G :=
    mem_leafSet.mpr ⟨_,_,_,_,_,_,t.swap.turn hb,rfl,rfl,rfl⟩
  rw [List.head_reverse] at h1
  rw [List.getLast_reverse] at h2
  exact ⟨_,h2,_,hl,t.middle_distinct hs,t.rotate.adj,h1⟩

/-- If x cannot be a leaf, a two-vertex path starting at x cannot
have a traceable complement. Attach the path by its other end. -/
theorem nonleaf_pair (hn : ¬HasHamiltonianPath G) (hk : 2 ≤ vertexConnectivity G)
    (hx : x ∉ leafSet G) (e : G.Adj x s) :
    ¬TraceableWithout (G.induce ({s}ᶜ : Set α)) (⟨x,e.ne⟩ : ↥({s}ᶜ : Set α)) := by
  rintro ⟨P,hd,hc,hm⟩
  obtain ⟨y,ey,ne⟩ := two_neighbors_of_connectivity hk s x
  let R := P.map Subtype.val
  have hr (v) : v ∈ R ↔ v ≠ x ∧ v ≠ s := by
    unfold R
    rw [List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨fun he => (hm _).mp ha (Subtype.ext he),a.2⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨v,b⟩,(hm _).mpr (fun he => a (congrArg Subtype.val he)),rfl⟩
  have hy := (hr y).mpr ⟨ne.symm,ey.ne.symm⟩
  have he := List.ne_nil_of_mem hy
  have hs : LeafTriple.Attached G x (R.getLast he) [s] R := by
    refine ⟨⟨by simpa using e,(List.isChain_map _).mpr hc,?_⟩,he,rfl,y,hy,ey⟩
    intro v
    have hR : R.Nodup := hd.map Subtype.val_injective
    by_cases a : v = x
    · simp [a,hR.count,hr,e.ne]
    by_cases b : v = s
    · simp [b,hR.count,hr,e.ne,e.ne.symm]
    · simp [a,b,Ne.symm a,Ne.symm b,hR.count,hr]
  exact hx (hs.restore hn).mem

end WOW199
