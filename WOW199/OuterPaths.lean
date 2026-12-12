/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ThreeArms
public import WOW199.BlockGrowth
public import WOW199.EndpointExterior

/-!
# A double visit away from a claw center

For such a visit the two outer arms form a path both with and without
the center. In both cases the remaining vertices can be traversed
starting at any one of them.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α}
  {A B C : List α} {x : α}

/-- A traceable part with a nonempty complement that can be traversed
from any chosen initial vertex. -/
structure FlexibleComplement (G : SimpleGraph α) (D : Finset α) : Prop where
  traceable : ∃ u, CycleSplice.starts G D u
  outside : ∃ v, v ∉ D
  flexible : ∀ v, v ∉ D → CycleSplice.starts G Dᶜ v

namespace FlexibleComplement

private lemma of_lists {P Q : List α} (hp : P ≠ []) (hq : Q ≠ [])
    (hpc : P.IsChain G.Adj) (hqc : Q.IsChain G.Adj)
    (h : ∀ y, P.count y + Q.count y = 1)
    (he : (∃ z, Q = [z]) ∨ G.Adj (Q.head hq) (Q.getLast hq)) :
    FlexibleComplement G P.toFinset := by
  have hpn : P.Nodup := List.nodup_iff_count_le_one.mpr fun y => by have := h y; omega
  have hqn : Q.Nodup := List.nodup_iff_count_le_one.mpr fun y => by have := h y; omega
  have hm (v) : v ∈ Q ↔ v ∈ P.toFinsetᶜ := by
    rw [mem_compl,List.mem_toFinset,← List.count_pos_iff,← List.count_pos_iff]
    have := h v
    omega
  refine ⟨⟨_,P,hp,hpn,hpc,fun v => List.mem_toFinset.symm,rfl⟩,
    ⟨_,mem_compl.mp ((hm _).mp (List.head_mem hq))⟩,fun v hv => ?_⟩
  rcases he with ⟨z,rfl⟩|he
  · have heq := List.mem_singleton.mp ((hm v).mpr (mem_compl.mpr hv))
    exact ⟨[z],hq,hqn,hqc,hm,heq.symm⟩
  · exact CycleSplice.start_any hq hqn hqc hm he v (mem_compl.mpr hv)

variable [Nontrivial α] {D : Finset α}

theorem confined (hd : FlexibleComplement G D) (hno : ¬HasHamiltonianPath G)
    {u v : α} (hu : CycleSplice.starts G D u) (e : G.Adj u v) : v ∈ D := by
  by_contra hv
  obtain ⟨_,L,_,hn,hc,hm,_⟩ :=
    Blocks.splice hu (hd.flexible v hv) disjoint_compl_right e
  apply hno
  apply hasHamiltonianPath_of_chain L hn hc
  intro y
  exact (hm y).mpr (by simp)

theorem length (hd : FlexibleComplement G D)
    (hc : G.Connected) (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (hno : ¬HasHamiltonianPath G) :
    pathOrderBound (vertexConnectivity G) ≤ D.card := by
  let E := D.filter (CycleSplice.starts G D)
  have he (u : α) : u ∈ E ↔ CycleSplice.starts G D u :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨CycleSplice.mem h,h⟩⟩
  obtain ⟨u,hu⟩ := hd.traceable
  exact Rotation.confined_length hc ht hk hno he ⟨u,(he u).mpr hu⟩ hd.outside
    (fun y hy _ e => hd.confined hno ((he y).mp hy) e)

end FlexibleComplement

namespace ThreeArms

theorem nested (s : ThreeArms G x A B C) (hno : ¬HasHamiltonianPath G)
    (hb : (x :: B.reverse).IsChain G.Adj) (hx : ¬ClawCenter G x) :
    ∃ D : Finset α, x ∉ D ∧ FlexibleComplement G D ∧ FlexibleComplement G (insert x D) := by
  have ha : A.reverse ≠ [] := by simpa using s.ea
  have h1 : (A.reverse ++ C).IsChain G.Adj := by
    apply MinimumCut.append_chain (List.isChain_reverse.mpr
      (s.ca.of_cons.imp fun _ _ e => e.symm)) s.cc.of_cons
    intro _ _
    rw [List.getLast_reverse]
    exact s.outer_edge hno hb hx
  have hn (v) : (A.reverse ++ C).count v + (x :: B).count v = 1 := by
    have := s.count v
    simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil] at this ⊢
    omega
  refine ⟨(A.reverse ++ C).toFinset,?_,?_,?_⟩
  · rw [List.mem_toFinset,← List.count_pos_iff]
    have := hn x
    rw [List.count_cons_self] at this
    omega
  · apply FlexibleComplement.of_lists (List.append_ne_nil_of_left_ne_nil ha _)
      (List.cons_ne_nil _ _) h1 s.cb hn
    right
    have e := (s.swap.turn hb).adj
    rw [List.head_reverse] at e
    change G.Adj x (([x] ++ B).getLast _)
    rw [List.getLast_append_of_ne_nil _ s.eb]
    exact e
  · have he : insert x (A.reverse ++ C).toFinset = (A.reverse ++ x :: C).toFinset := by
      ext y
      simp
    rw [he]
    exact FlexibleComplement.of_lists (List.append_ne_nil_of_left_ne_nil ha _)
      s.eb s.through s.cb.of_cons s.path_count (s.inner_edge hno hb hx)

end ThreeArms

theorem HasDoubleVisits.nested (hd : HasDoubleVisits G) (hno : ¬HasHamiltonianPath G)
    (h : ¬G.IsClique {y | G.Adj x y}) (hx : ¬ClawCenter G x) :
    ∃ D : Finset α, x ∉ D ∧ FlexibleComplement G D ∧ FlexibleComplement G (insert x D) := by
  obtain ⟨_,hc,hn⟩ := hd x h
  obtain ⟨_,_,_,s,hb⟩ := ThreeArms.of_double hno hc hn
  exact s.nested hno hb hx

end WOW199
