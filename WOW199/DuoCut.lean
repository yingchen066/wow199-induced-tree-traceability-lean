/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.IndepRegions

/-!
# Endpoints common to the restrictions for all cuts

The set of possible endpoints of two-path covers is disjoint from
every W whose deletion leaves at least |W| + 2 paths necessary.
Vertices outside this endpoint set must have claws into it, provided
simplicial vertices are omittable and double visits are available.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {x : α} {A B C : List α} {W : Finset α}

/-- Either orientation and either path may be chosen. -/
def DuoEnd (G : SimpleGraph α) (x : α) : Prop :=
  ∃ A B, PathDuo G (x :: A) B

theorem TraceableWithout.endpoint (h : TraceableWithout G x) : DuoEnd G x := by
  obtain ⟨L,hn,hc,hm⟩ := h
  refine ⟨[],L,List.IsChain.singleton _,hc,fun v => ?_⟩
  by_cases he : v = x
  · simp [hn.count,hm,he]
  · rw [List.count_cons_of_ne (Ne.symm he),List.count_nil,hn.count,ite_eq_left ((hm v).mpr he),zero_add]

theorem ThreeArms.head_endpoint (s : ThreeArms G x A B C) :
    DuoEnd G (A.head s.ea) := by
  obtain ⟨a,L,rfl⟩ := List.exists_cons_of_ne_nil s.ea
  exact ⟨L,_,s.swap.duo.swap⟩

/-- Joining two arm heads frees the center as an endpoint of the
path through the third arm. -/
theorem ThreeArms.join_heads (s : ThreeArms G x A B C)
    (e : G.Adj (A.head s.ea) (C.head s.ec)) : DuoEnd G x := by
  refine ⟨B,A.reverse ++ C,s.cb,?_,fun v => ?_⟩
  · apply MinimumCut.append_chain (List.isChain_reverse.mpr
      (s.ca.of_cons.imp fun _ _ e => e.symm)) s.cc.of_cons
    intro _ _
    rw [List.getLast_reverse]
    exact e
  · have := s.count v
    simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil] at this ⊢
    omega

/-- Any three-arm tree rooted at an unavailable endpoint has three
pairwise nonadjacent heads. No reversibility hypothesis is needed. -/
theorem ThreeArms.claw_endpoints (s : ThreeArms G x A B C) (hx : ¬DuoEnd G x) :
    ∃ a b c, DuoEnd G a ∧ DuoEnd G b ∧ DuoEnd G c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c := by
  exact ⟨_,_,_,s.head_endpoint,s.rotate.head_endpoint,s.rotate.rotate.head_endpoint,
    s.disjoint (List.head_mem _) (List.head_mem _),
    (s.rotate.rotate.disjoint (List.head_mem _) (List.head_mem _)).symm,
    s.rotate.disjoint (List.head_mem _) (List.head_mem _),s.adj,s.rotate.adj,s.rotate.rotate.adj,
    fun e => hx (s.rotate.join_heads e.symm),fun e => hx (s.join_heads e),
    fun e => hx (s.swap.join_heads e)⟩

variable [Fintype α]

private lemma two_segments (hc : A.IsChain G.Adj) (hd : B.IsChain G.Adj)
    (hn : (A ++ B).Nodup) (hm : ∀ v ∉ W, v ∈ A ++ B) :
    pathCoverNumber (G.induce ((W : Set α)ᶜ)) ≤
      ((A ++ B).filter (fun v => decide (v ∈ W))).length + 2 := by
  obtain ⟨P,hP,he,h1⟩ := Region.pieces hc W
  obtain ⟨Q,hQ,hf,h2⟩ := Region.pieces hd W
  have h := Region.cover_of_pieces (G := G) hn hm (P := P ++ Q)
    (fun R hR => (List.mem_append.mp hR).elim (hP R) (hQ R))
    (by rw [List.flatten_append,List.map_append,he,hf,List.filter_append])
  rw [List.filter_append,List.length_append]
  rw [List.length_append] at h
  omega

omit [Fintype α] in
private lemma count_cut {L : List α} (hn : L.Nodup) (hm : ∀ x, x ∈ L) (W : Finset α) :
    (L.filter (fun v => decide (v ∈ W))).length = W.card := by
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext v
  simp [hm]

theorem PathDuo.cut (s : PathDuo G A B) (W : Finset α) :
    pathCoverNumber (G.induce ((W : Set α)ᶜ)) ≤ W.card+2 := by
  have hn : (A ++ B).Nodup := List.nodup_iff_count_le_one.mpr fun v => by
    rw [List.count_append,s.cover]
  have hm (v) := List.mem_append.mpr (s.mem v)
  have := two_segments (W := W) s.first s.second hn (fun v _ => hm v)
  rwa [count_cut hn hm] at this

theorem DuoEnd.avoid (h : DuoEnd G x)
    (hg : W.card+2 ≤ pathCoverNumber (G.induce ((W : Set α)ᶜ))) : x ∉ W := by
  intro hx
  obtain ⟨A,B,s⟩ := h
  have hn : ((x :: A) ++ B).Nodup := List.nodup_iff_count_le_one.mpr fun v => by
    rw [List.count_append,s.cover]
  have hm (v) := List.mem_append.mpr (s.mem v)
  have hc := count_cut hn hm W
  have ht : (A ++ B).Nodup := (List.nodup_cons.mp hn).2
  have h0 : ∀ v ∉ W, v ∈ A ++ B := fun v hv =>
    (List.mem_cons.mp (hm v)).resolve_left (fun he => hv (he ▸ hx))
  have := two_segments s.first.of_cons s.second ht h0
  rw [List.cons_append,List.filter_cons_of_pos (by simpa using hx),List.length_cons] at hc
  omega

end WOW199
