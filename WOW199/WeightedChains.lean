/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.RootedBranch

/-!
# Rooted branches on both ends of a chain

A component may receive any weight that it supports at every incident
row. Each private component then supplies an entire branch instead of
a single leaf. The chain itself is expanded before attaching branches.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

/-- Join two induced trees at a common root, provided that no other
vertex on the first side sees the second side. -/
lemma graft_inducedTree {T U : Finset α} {x : α}
    (ht : (G.induce (T : Set α)).IsTree) (hx : x ∈ T)
    (hu : (G.induce ((insert x U : Finset α) : Set α)).IsTree)
    (hxu : x ∉ U)
    (hcross : ∀ v ∈ U, ∀ a ∈ T, G.Adj v a → a = x) :
    (G.induce ((T ∪ U : Finset α) : Set α)).IsTree := by
  let B : Bool → Finset α := fun b => if b then U else T.erase x
  have he : T ∪ U = insert x (univ.biUnion B) := by
    rw [show (univ : Finset Bool) = {false,true} from by decide,biUnion_insert,singleton_biUnion]
    simp only [B,Bool.false_eq_true,ite_false,ite_true,← insert_union,insert_erase hx]
  rw [he]
  apply inducedTree_biUnion
  · rintro (_|_) _
    · change (G.induce ((insert x (T.erase x) : Finset α) : Set α)).IsTree
      rw [insert_erase hx]
      exact ht
    · exact hu
  · rintro (_|_) _ <;> simp [B,hxu]
  · rintro (_|_) (_|_) _ _ h <;> try exact (h rfl).elim
    · intro v hv a ha hva
      exact (mem_erase.mp hv).1 (hcross a ha v (mem_of_mem_erase hv) hva.symm)
    · intro v hv a ha hva
      exact (mem_erase.mp ha).1 (hcross v hv a (mem_of_mem_erase ha) hva)

variable [Fintype α] {S : Finset α}

/-- Attach private components one by one. An attachment can be at any
vertex of the current tree that lies in the cut. -/
lemma private_components_weight
    (w : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → ℕ)
    (hw : ∀ x ∈ S, ∀ c ∈ compNbhd G S x, w c ≤ compBranchWeight G S x c)
    (U : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (T : Finset α) (ht : (G.induce (T : Set α)).IsTree)
    (hU : ∀ c ∈ U, ∃ x ∈ T, x ∈ S ∧ c ∈ compNbhd G S x ∧
      ∀ y ∈ T, y ∈ S → c ∈ compNbhd G S y → y = x)
    (ha : ∀ u ∈ T, ∀ hu : u ∉ S,
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨u,hu⟩ ∉ U) :
    T.card + ∑ c ∈ U, w c ≤ largestInducedTreeSize G := by
  induction U using Finset.induction_on generalizing T with
  | empty => simpa using card_le_largestInducedTreeSize ht
  | @insert c U hc ih =>
    let H := G.induce ((S : Set α)ᶜ)
    obtain ⟨x,hxt,hxs,hcx,huniq⟩ := hU c (mem_insert_self _ _)
    obtain ⟨B,hsize,hB,hbt⟩ := exists_compBranchWeight hcx
    have hd : Disjoint T B := by
      apply Finset.disjoint_left.mpr
      intro u hu hb
      obtain ⟨hus,he⟩ := hB u hb
      exact ha u hu hus (mem_insert.mpr (.inl he))
    have htree := graft_inducedTree ht hxt hbt (Finset.disjoint_left.mp hd hxt) (by
      intro v hv y hy hvy
      obtain ⟨hvs,he⟩ := hB _ hv
      by_cases hys : y ∈ S
      · exact huniq y hy hys (mem_compNbhd.mpr ⟨⟨v,hvs⟩,he,hvy.symm⟩)
      have hh : H.Adj ⟨y,hys⟩ ⟨v,hvs⟩ := hvy.symm
      exact (ha y hy hys (mem_insert.mpr
        (.inl ((ConnectedComponent.sound hh.reachable).trans he)))).elim)
    have h := ih _ htree (by
      intro d hd
      obtain ⟨y,hy,hys,hdy,hunique⟩ := hU d (mem_insert_of_mem hd)
      refine ⟨y,mem_union_left _ hy,hys,hdy,fun u hu hus => hunique _ ?_ hus⟩
      exact (mem_union.mp hu).resolve_right fun hb => (hB _ hb).choose hus) (by
      intro v hv hvs hm
      rcases mem_union.mp hv with h|h
      · exact ha v h hvs (mem_insert_of_mem hm)
      · exact hc ((hB _ h).choose_spec ▸ hm))
    rw [card_union_of_disjoint hd,hsize] at h
    rw [sum_insert hc]
    have := hw x hxs c hcx
    omega


/-- Simultaneous lower bounds on rooted branches give an additive
measure that can be used in the shortest-chain argument. -/
theorem weighted_chain_bound
    (w : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → ℕ)
    (hw : ∀ x ∈ S, ∀ c ∈ compNbhd G S x, w c ≤ compBranchWeight G S x c) :
    BranchChainBound G S (fun U => ∑ c ∈ U, w c) := by
  intro W hWne hWS hWnd hstep hnc Lx Ly hdis hxh hxo hyl hyo
  obtain ⟨P,hp,hpn,hpc,hpnc,hlen,hhead,hlast,hmem,h3⟩ :=
    expand_aux_chain G S W hWne hWS hWnd hstep hnc
  let H := G.induce ((S : Set α)ᶜ)
  have havoid : ∀ u ∈ P.toFinset, ∀ hu : u ∉ S,
      H.connectedComponentMk ⟨u,hu⟩ ∉ Lx ∪ Ly := by
    intro u hu hus
    rcases hmem u (List.mem_toFinset.mp hu) with h|⟨_,i,hi,h₁,h₂⟩
    · exact (hus (hWS u h)).elim
    intro h
    rcases mem_union.mp h with hx|hy
    · exact hxo _ hx (i+1) hi (by omega) h₂
    · exact hyo _ hy i (by omega) hi h₁
  have htree := isTree_induce_of_chordless_chain P hp hpn hpc hpnc
  have hps : ∀ u ∈ P.toFinset, u ∈ S → u ∈ W := by
    intro u hu hus
    exact (hmem u (List.mem_toFinset.mp hu)).resolve_right fun h => h.choose hus
  have hh := private_components_weight w hw (Lx ∪ Ly) _ htree (by
    intro c hc
    rcases mem_union.mp hc with hx|hy
    · refine ⟨W.head hWne,List.mem_toFinset.mpr (hhead ▸ List.head_mem hp),
        hWS _ (List.head_mem hWne),mem_compNbhd.mpr (hxh c hx),?_⟩
      intro u hu hus ha
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (hps u hu hus)
      have hi0 : i = 0 := by
        by_contra! h
        exact hxo c hx i hi (by omega) (mem_compNbhd.mp ha)
      subst i
      exact (List.head_eq_getElem_zero hWne).symm
    · refine ⟨W.getLast hWne,List.mem_toFinset.mpr (hlast ▸ List.getLast_mem hp),
        hWS _ (List.getLast_mem hWne),mem_compNbhd.mpr (hyl c hy),?_⟩
      intro u hu hus ha
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (hps u hu hus)
      have hie : i = W.length-1 := by
        by_contra! h
        exact hyo c hy i hi (by omega) (mem_compNbhd.mp ha)
      subst i
      exact (List.getLast_eq_getElem hWne).symm) havoid
  rw [List.toFinset_card_of_nodup hpn,sum_union hdis] at hh
  dsimp only
  exact ⟨by omega,fun h₁ h₂ => by have := h3 h₁ h₂; omega⟩

end WOW199
