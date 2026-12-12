/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ContractionPath

/-!
# Vertex deletion in a minimum-order counterexample

When a path omitting x is impossible, deleting x must lose one unit
of connectivity while preserving the maximum induced tree order.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} {G : SimpleGraph α} {x y : α}

namespace Contract

lemma deletion_path [DecidableEq α]
    (h : HasHamiltonianPath (G.induce ({x}ᶜ : Set α))) : TraceableWithout G x := by
  obtain ⟨_,_,p,hp⟩ := h
  refine ⟨p.support.map Subtype.val,hp.isPath.support_nodup.map Subtype.val_injective,
    (List.isChain_map _).mpr p.isChain_adj_support,fun v => ?_⟩
  rw [List.mem_map]
  exact ⟨by rintro ⟨a,_,rfl⟩; exact a.2,fun h => ⟨⟨v,h⟩,hp.mem_support _,rfl⟩⟩

variable [Fintype α] [DecidableEq α]

theorem deletion_bound (x : α) (k : ℕ)
    (hsize : k+2 ≤ Fintype.card α) (hlarge : 3 ≤ Fintype.card α)
    (h : ∀ S : Finset α, x ∈ S → S.card ≤ k → (G.induce ((S : Set α)ᶜ)).Connected) :
    k ≤ vertexConnectivity (G.induce ({x}ᶜ : Set α)) := by
  have hc := delete_card x
  let : Nontrivial ↥({x}ᶜ : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply card_le_vertexConnectivity_of_forall_connected (by omega)
  intro S hs
  let R := insert x (S.image Subtype.val)
  have hr : R.card ≤ k :=
    (card_insert_le _ _).trans ((Nat.succ_le_succ card_image_le).trans hs)
  have hg := h R (mem_insert_self _ _) hr
  let f : G.induce ((R : Set α)ᶜ) →g
      (G.induce ({x}ᶜ : Set α)).induce ((S : Set _)ᶜ) :=
    ⟨fun a =>
      ⟨⟨a.val,fun he => a.2 (mem_insert.mpr (.inl he))⟩,
        fun hh => a.2 (mem_insert_of_mem (mem_image.mpr ⟨_,hh,rfl⟩))⟩,
      fun e => e⟩
  have surj : Function.Surjective f := by
    intro b
    have hb : b.val.val ∉ R := by
      intro hm
      obtain ⟨a,ha,e⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left b.val.2)
      exact b.2 (Subtype.ext e ▸ ha)
    exact ⟨⟨_,hb⟩,rfl⟩
  let : Nonempty ↥((S : Set ↥({x}ᶜ : Set α))ᶜ) := hg.nonempty.map f
  refine ⟨fun u v => ?_⟩
  obtain ⟨a,rfl⟩ := surj u
  obtain ⟨b,rfl⟩ := surj v
  exact (hg a b).map f

/-- The disjunction avoids any assumption that x is in a minimum cut. -/
theorem delete_or_cut (G : SimpleGraph α) (x : α)
    (hsize : vertexConnectivity G + 2 ≤ Fintype.card α) (hlarge : 3 ≤ Fintype.card α) :
    vertexConnectivity G ≤ vertexConnectivity (G.induce ({x}ᶜ : Set α)) ∨
      (CommonMinCut G x x ∧
       vertexConnectivity (G.induce ({x}ᶜ : Set α)) + 1 = vertexConnectivity G) := by
  by_cases h : vertexConnectivity G ≤ vertexConnectivity (G.induce ({x}ᶜ : Set α))
  · exact .inl h
  right
  constructor
  · by_contra hn
    apply h
    apply deletion_bound _ _ hsize hlarge
    intro S hx hs
    rcases hs.eq_or_lt with he|hl
    · exact by_contra fun hc => hn ⟨S,he,hx,hx,hc⟩
    · exact connected_induce_compl_of_card_lt_vertexConnectivity hl
  · have hle : vertexConnectivity G - 1 ≤ vertexConnectivity (G.induce ({x}ᶜ : Set α)) := by
      apply deletion_bound _ _ (by omega) hlarge
      exact fun _ _ hs => connected_induce_compl_of_card_lt_vertexConnectivity (by omega)
    omega

end Contract

/-- Only the instances obtained by deleting a vertex or contracting
one incident edge are needed for the induction on the order. -/
def SmallerAt [Fintype α] [DecidableEq α] (x : α) : Prop :=
  ∀ H : SimpleGraph ↥({x}ᶜ : Set α), H.Connected →
    largestInducedTreeSize H - 2 ≤ vertexConnectivity H → HasHamiltonianPath H

variable [Fintype α] [DecidableEq α]

theorem SmallerAt.vertex (hs : SmallerAt x)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (hsize : vertexConnectivity G + 2 ≤ Fintype.card α)
    (hno : ¬TraceableWithout G x) :
    CommonMinCut G x x ∧
    vertexConnectivity (G.induce ({x}ᶜ : Set α)) + 1 = vertexConnectivity G ∧
    largestInducedTreeSize (G.induce ({x}ᶜ : Set α)) = largestInducedTreeSize G ∧
    largestInducedTreeSize G = vertexConnectivity G + 2 := by
  have hd := Contract.delete_or_cut G x hsize (by omega)
  have hl := largestInducedTreeSize_induce_le G ({x}ᶜ : Set α)
  have hm : vertexConnectivity G ≤ vertexConnectivity (G.induce ({x}ᶜ : Set α)) + 1 := by
    rcases hd with h|⟨_,h⟩ <;> omega
  have hn : ¬largestInducedTreeSize (G.induce ({x}ᶜ : Set α)) - 2 ≤
      vertexConnectivity (G.induce ({x}ᶜ : Set α)) :=
    fun h => hno (Contract.deletion_path (hs _ (connected_of_one_le_vertexConnectivity (by omega)) h))
  obtain ⟨hcut,he⟩ := hd.resolve_left (by omega)
  exact ⟨hcut,he,by omega,by omega⟩

theorem SmallerAt.edge (hs : SmallerAt y)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (hsize : vertexConnectivity G + 2 ≤ Fintype.card α)
    (hn : ¬HasHamiltonianPath G) (ex : ¬TraceableWithout G x)
    (ey : ¬TraceableWithout G y) (e : G.Adj x y) :
    CommonMinCut G x y ∨ BullEdge G x y := by
  by_contra! h
  have hc := vertexConnectivity_contractEdge e.ne hsize (by omega) h.1
  have hl := largestInducedTreeSize_contractEdge e h.2
  have hp := hs _ (connected_of_one_le_vertexConnectivity (by omega))
    ((Nat.sub_le_sub_right hl 2).trans (ht.trans hc))
  exact ey (((Contract.open_path e hp).resolve_left hn).resolve_left ex)

end WOW199
