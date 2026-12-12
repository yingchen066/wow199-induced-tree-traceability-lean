/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.SplitRow

/-!
# Traceability from small equality cuts

An exceptional non-clique component allows the stronger marked
indegree estimate. If it has a cut vertex, moving that vertex into the
cut gives a low row, so we can use the other directed path criterion.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G)
    (S : Finset α) (hs : 2 ≤ S.card)
    (he : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card)

include hconn hκ hk hs he

/-- Clique components with arbitrary contacts and edges in the cut. -/
theorem wow199_traceable_of_clique_equality
    (hn : 3*S.card ≤ 4*vertexConnectivity G+1 ∨
      (2*S.card < 3*vertexConnectivity G ∧ ∃ z ∈ S, (compNbhd G S z).card ≤ 2))
    (hcl : ∀ c, G.IsClique (cutPart G S c : Set α)) : HasHamiltonianPath G := by
  by_contra hno
  obtain ⟨d⟩ := (Nat.card_pos_iff.mp
    (by omega : 0 < Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)).1
  obtain ⟨x,hx,_,hxd,_⟩ := wow199_equality_cut_branch G hconn hκ hk S hs he d
  obtain ⟨v,hv,ha⟩ := mem_compNbhd.mp hxd
  obtain ⟨L,hl,hnd,hch,hmem,hhead⟩ :=
    ak3_clique_ham_start (hcl d) (mem_cutPart.mpr ⟨v.2,hv⟩)
  obtain ⟨f,_,hf⟩ := match_entrances G hconn hκ hno S hs he d (fun c _ => hcl c)
    hx hxd ⟨L,hl,hnd,hch,hmem,hhead.symm ▸ ha⟩
  exact hno (traceable_of_clique_entrances hκ hk hf (by omega) hn hcl)

/-- The possible exceptional column only needs one accessible path.
This case does not require enlarging the cut. -/
theorem wow199_traceable_of_accessible_exception
    (hn : 2*S.card+2 ≤ 3*vertexConnectivity G)
    {d : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (hd : ¬ G.IsClique (cutPart G S d : Set α))
    {x : α} (hx : x ∈ S) (hxd : d ∈ compNbhd G S x)
    (hp : ∃ (P : List α) (hp : P ≠ []), P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ v, v ∈ P ↔ v ∈ cutPart G S d) ∧ G.Adj x (P.head hp)) : HasHamiltonianPath G := by
  by_contra hno
  have hcl : ∀ c, c ≠ d → G.IsClique (cutPart G S c : Set α) := by
    intro c hc
    rcases wow199_equality_cut_attachments G hconn hκ hk S hs he c d hc with h|h
    · exact fun _ hu _ hv hne => h.1 (mem_cutPart.mp hu) (mem_cutPart.mp hv) hne
    · exact (hd fun _ hu _ hv hne => h.1 (mem_cutPart.mp hu) (mem_cutPart.mp hv) hne).elim
  obtain ⟨f,_,hf⟩ := match_entrances G hconn hκ hno S hs he d hcl hx hxd hp
  exact hno (traceable_of_exceptional_entrances hκ hk hf (by omega) hn hd hcl)

/-- An arbitrary non-clique component, including one with cut vertices. -/
theorem wow199_traceable_of_nonclique_equality
    (hn : 2*S.card+2 < 3*vertexConnectivity G)
    {d : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (hd : ¬ G.IsClique (cutPart G S d : Set α)) : HasHamiltonianPath G := by
  by_contra hno
  have hstable : ∀ z ∉ S,
      Nat.card (G.induce (((insert z S : Finset α) : Set α)ᶜ)).ConnectedComponent ≤
        Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
    intro z hz
    by_contra! h
    let T := insert z S
    have ht : T.card = S.card+1 := card_insert_of_notMem hz
    have ht2 : 2 ≤ T.card := by omega
    have ht' := wow199_one_tough_of_not_traceable G hconn hκ hno T (card_pos.mp (by omega))
    change _ < Nat.card (G.induce ((T : Set α)ᶜ)).ConnectedComponent at h
    have het : Nat.card (G.induce ((T : Set α)ᶜ)).ConnectedComponent = T.card := by omega
    have hzt : z ∈ T := mem_insert_self _ _
    have hdeg : (compNbhd G T z).card ≤ 2 := by
      have hb := restore_single_bound G S hz
      dsimp only at hb
      unfold T at het ht ⊢
      omega
    have hcl := equality_low_row_cliques G hκ T ht2 het (by omega) hzt hdeg
    exact hno (wow199_traceable_of_clique_equality G hconn hκ hk T ht2 het
      (.inr ⟨by omega,z,hzt,hdeg⟩) hcl)
  obtain ⟨x,hx,_,hxd,hb⟩ := wow199_equality_cut_branch G hconn hκ hk S hs he d
  exact hno (wow199_traceable_of_accessible_exception G hconn hκ hk S hs he hn.le hd hx hxd
    (cutPart_chain_of_branch (cutPart_no_cut_vertex G S hstable d) hx hxd hb))

/-- No assumption on the graphs left by the cut. -/
theorem wow199_small_equality
    (hn : 3*S.card ≤ 4*vertexConnectivity G+1)
    (hm : 2*S.card+2 < 3*vertexConnectivity G) : HasHamiltonianPath G := by
  by_cases hcl : ∀ c, G.IsClique (cutPart G S c : Set α)
  · exact wow199_traceable_of_clique_equality G hconn hκ hk S hs he (.inl hn) hcl
  push Not at hcl
  obtain ⟨d,hd⟩ := hcl
  exact wow199_traceable_of_nonclique_equality G hconn hκ hk S hs he hm hd

end WOW199
