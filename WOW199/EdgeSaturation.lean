/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EdgeCopies

/-!
# Maximal extensions preserving the conjecture's inequality
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

omit [Fintype α] in
theorem TraceableWithout.induced [Nontrivial α] {x : α} (ho : TraceableWithout G x) :
    HasHamiltonianPath (G.induce ({x}ᶜ : Set α)) := by
  obtain ⟨y,hy⟩ := exists_ne x
  let : Nonempty ↥({x}ᶜ : Set α) := ⟨⟨y,hy⟩⟩
  obtain ⟨L,hl,hc,hm⟩ := ho
  let P := L.attachWith (fun v => v ∈ ({x}ᶜ : Set α)) (fun v => (hm v).mp)
  have he : P.map Subtype.val = L := List.attachWith_map_subtype_val _
  rw [← he] at hl hc
  rw [List.isChain_map] at hc
  refine hasHamiltonianPath_of_chain P (List.Nodup.of_map _ hl) hc ?_
  intro v
  have h : v.val ∈ P.map Subtype.val := he.symm ▸ (hm v.val).mpr v.2
  obtain ⟨u,hu,e⟩ := List.mem_map.mp h
  exact Subtype.ext e ▸ hu

/-- No strict supergraph on this vertex set remains a counterexample. -/
def ThresholdMaximal (G : SimpleGraph α) : Prop :=
  ∀ H : SimpleGraph α, G < H →
    largestInducedTreeSize H - 2 ≤ vertexConnectivity H → HasHamiltonianPath H

theorem saturated_extension (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) :
    ∃ H : SimpleGraph α, G ≤ H ∧ largestInducedTreeSize H - 2 ≤ vertexConnectivity H ∧
      ¬HasHamiltonianPath H ∧ ThresholdMaximal H := by
  let U := {H : SimpleGraph α | G ≤ H ∧
    largestInducedTreeSize H - 2 ≤ vertexConnectivity H ∧ ¬HasHamiltonianPath H}
  obtain ⟨H,⟨hle,ht',hn'⟩,hmax⟩ := U.toFinite.exists_maximal ⟨G,le_rfl,ht,hn⟩
  refine ⟨H,hle,ht',hn',fun D hd hb => ?_⟩
  by_contra hno
  exact hd.not_ge (hmax ⟨hle.trans hd.le,hb,hno⟩ hd.le)

theorem ThresholdMaximal.walks (h : ThresholdMaximal G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) : HasSpanningWalks G := by
  intro x hx
  let : Nonempty α := ⟨x⟩
  have he := le_localComplete G x
  apply (localComplete_traceable_iff G x).mp
  exact h _ (lt_of_le_of_ne he (fun e =>
      (missingPairs_localComplete_lt hx).ne (congrArg missingPairs e.symm)))
    ((Nat.sub_le_sub_right (largestInducedTreeSize_localComplete G x) 2).trans
      (ht.trans (vertexConnectivity_mono he)))

/-- The threshold is measured *after* the edge is inserted. -/
theorem ThresholdMaximal.single (hs : ThresholdMaximal G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    {x y : α} (hne : x ≠ y) (he : ¬G.Adj x y) :
    HasHamiltonianPath (G ⊔ edge x y) ∨
      ∃ A B, RootPair G x y A B ∧ vertexConnectivity (G ⊔ edge x y) + 3 ≤ A.card + B.card := by
  have hlt : G < G ⊔ edge x y := lt_of_le_not_ge le_sup_left (fun h =>
    he (h ((sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,hne⟩)))))
  have hk := vertexConnectivity_mono hlt.le
  apply or_iff_not_imp_left.mpr
  intro hn
  have h := mt (hs _ hlt) hn
  exact (RootPair.threshold (G := G) (x := x) (y := y)
    (n := vertexConnectivity (G ⊔ edge x y) + 2) (by omega)).mp (by omega)

theorem ThresholdMaximal.unavailable (hs : ThresholdMaximal G) (hn : ¬HasHamiltonianPath G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    {x y : α} (hy : ¬DuoEnd G y) (hne : x ≠ y) (he : ¬G.Adj x y) :
    ∃ A B, RootPair G x y A B ∧ vertexConnectivity (G ⊔ edge x y) + 3 ≤ A.card + B.card ∧
      ∀ z, G.Adj z x → G.Adj z y → ∃ v ∈ A ∪ B, v ≠ x ∧ v ≠ y ∧ G.Adj z v := by
  obtain ⟨A,B,p,h⟩ := (hs.single ht hne he).resolve_left fun hp => hy (DuoEnd.of_edge hn hp)
  have := vertexConnectivity_mono (show G ≤ G ⊔ edge x y from le_sup_left)
  exact ⟨A,B,p,h,fun _ => p.extra_contact (by omega)⟩

/-- The conclusion holds for arbitrarily many added edges meeting W.
It is sufficient even to preserve the lower bound outside W. -/
theorem ThresholdMaximal.cut (h : ThresholdMaximal G) {D : SimpleGraph α} (he : G < D)
    {W : Finset α} (hg : W.card+2 ≤ pathCoverNumber (D.induce ((W : Set α)ᶜ))) :
    vertexConnectivity D + 3 ≤ largestInducedTreeSize D := by
  by_contra! hn
  have := Region.cover_after_deletion (h _ he (by omega)) W
  omega

/-- Among failures with the prescribed visits and simplicial deletions,
minimize the number of simplicial vertices. Enlarging the graph on its
current vertex set can only lose simplicial vertices. A fresh blow-up
restores the visits without increasing this number. -/
theorem saturate_visits.{u}
    {V : Type u} [Fintype V] [DecidableEq V] [Nontrivial V] {D : SimpleGraph V}
    (hc : D.Connected) (ht : largestInducedTreeSize D - 2 ≤ vertexConnectivity D)
    (hn : ¬HasHamiltonianPath D) (hd : HasDoubleVisits D)
    (ho : ∀ x, D.IsClique {v | D.Adj x v} → TraceableWithout D x) :
    ∃ (β : Type u) (_ : Fintype β) (_ : DecidableEq β) (_ : Nontrivial β) (H : SimpleGraph β),
      H.indepNum ≤ D.indepNum ∧ vertexConnectivity D ≤ vertexConnectivity H ∧ H.Connected ∧
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H ∧ ¬HasHamiltonianPath H ∧
      HasDoubleVisits H ∧ (∀ x, H.IsClique {v | H.Adj x v} → TraceableWithout H x) ∧
      ThresholdMaximal H := by
  let P := fun n => ∃ (β : Type u) (_ : Fintype β) (_ : DecidableEq β) (_ : Nontrivial β)
    (G : SimpleGraph β), (simplicialSet G).card = n ∧ G.indepNum ≤ D.indepNum ∧
      vertexConnectivity D ≤ vertexConnectivity G ∧ G.Connected ∧
      largestInducedTreeSize G - 2 ≤ vertexConnectivity G ∧ ¬HasHamiltonianPath G ∧
      HasDoubleVisits G ∧ ∀ x, G.IsClique {v | G.Adj x v} → TraceableWithout G x
  have hp : ∃ n, P n := ⟨_,V,_,_,inferInstance,D,rfl,le_rfl,le_rfl,hc,ht,hn,hd,ho⟩
  obtain ⟨β,f,d,t,G,he,hi,hk,hcG,htG,hnG,hdG,hoG⟩ := Nat.find_spec hp
  obtain ⟨H,hle,htH,hnH,hsH⟩ := saturated_extension htG hnG
  have hcH := hcG.mono hle
  have hkH := hk.trans (vertexConnectivity_mono hle)
  have hiH := le_trans (indepNum_projection (G := G) (H := H) id
    (fun _ _ ne h => hle (h.resolve_left ne))) hi
  have hsub := hdG.walks.simplicial_subset hle hnH
  have hoH (x) (hx : H.IsClique {v | H.Adj x v}) : TraceableWithout H x := by
    obtain ⟨L,hL,hcL,hm⟩ := hoG x (mem_simplicialSet.mp (hsub (mem_simplicialSet.mpr hx)))
    exact ⟨L,hL,hcL.imp (fun _ _ e => hle e),hm⟩
  have heq : simplicialSet H = simplicialSet G := by
    apply eq_of_subset_of_card_le hsub
    obtain ⟨w,hpos,hfix,hno,hvis⟩ := CriticalVisits.fixed_blowup (hsH.walks htH) hnH
    let K := cliqueBlowup H w
    let : Nontrivial (Σ v, Fin (w v)) := cliqueBlowup_nontrivial hpos
    have hkK := cliqueBlowup_connectivity H hpos
    have hcK : K.Connected := connected_of_one_le_vertexConnectivity
      ((one_le_vertexConnectivity_of_connected hcH).trans hkK)
    rw [he]
    refine le_trans (Nat.find_min' hp (m := (simplicialSet K).card) ?_)
      (simplicialSet_copies hpos hfix)
    refine ⟨_,_,_,inferInstance,K,rfl,(indepNum_cliqueBlowup_le hle w).trans hi,hkH.trans hkK,
      hcK,?_,hno,hvis,?_⟩
    · unfold K
      rw [cliqueBlowup_tree_eq H hcH w hpos]
      exact htH.trans hkK
    · intro x hx
      have hbase := EdgeCopies.base_clique hpos hx
      exact EdgeCopies.deletion hpos (hfix x.1 hbase) (hoH x.1 hbase)
  refine ⟨β,f,d,t,H,hiH,hkH,hcH,htH,hnH,?_,hoH,hsH⟩
  intro x hx
  obtain ⟨L,hL,hm⟩ := hdG x (fun h => hx (mem_simplicialSet.mp
    (heq.symm ▸ mem_simplicialSet.mpr h : x ∈ simplicialSet H)))
  exact ⟨L,hL.imp (fun _ _ e => hle e),hm⟩

end WOW199
