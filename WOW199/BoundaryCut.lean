/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.BoundaryCycle
public import WOW199.BoundaryLift
public import WOW199.ToughBudget

/-!
# Traceability when c(G−S) = |S| = 2κ

There are more than κ full rows, so every component meets one
and is a clique. The deficit estimate permits a cycle with two
protected rows. Opening it at the right place gives a spanning path.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph TightCut TightCut.Large
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (S : Finset α)
    (hs : S.card = 2*vertexConnectivity G)
    (he : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card)
include hconn hκ hk hs he

theorem wow199_boundary_full_rows :
    vertexConnectivity G < (big (fun x : ↥S => compNbhd G S x.1) (vertexConnectivity G)).card := by
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  exact (Equality.rows_of_cut G hconn hκ hk S he (r := 0) (by omega)).majority

theorem wow199_boundary_attachments
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    HasCompleteAttachment G S c := by
  set k := vertexConnectivity G
  let M := fun x : ↥S => compNbhd G S x.1
  let A := univ.filter fun x => c ∈ M x
  have hl : k ≤ A.card := tight_column_degree G S (by omega) c
  have hp : k < (big M k).card := wow199_boundary_full_rows G hconn hκ hk S hs he
  have hmeet : ¬ Disjoint A (big M k) := by
    intro hd
    have := card_le_univ (A ∪ big M k)
    rw [card_union_of_disjoint hd,Fintype.card_coe,hs] at this
    omega
  obtain ⟨x,hx,hb⟩ := not_disjoint_iff.mp hmeet
  have hc : c ∈ compNbhd G S x.1 := (mem_filter.mp hx).2
  have hd := in_big.mp hb
  change (compNbhd G S x.1).card = k+1 at hd
  exact Equality.complete x.2 (by omega) hc (by have := Equality.branch_room hκ x.2 hc; omega)

/-- The entire boundary case. The cut may have internal edges and
its attachments to the components need not be uniform. -/
theorem wow199_traceable_of_boundary_equality : HasHamiltonianPath G := by
  by_contra hno
  set k := vertexConnectivity G
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let M := fun x : ↥S => compNbhd G S x.1
  have hrows : Equality.Rows M k 0 :=
    Equality.rows_of_cut G hconn hκ hk S he (by omega)
  have hmin : ∀ x, 2 ≤ (M x).card := by
    intro x
    have hsub : {x.1} ⊆ S := singleton_subset_iff.mpr x.2
    have hc : (S \ {x.1}).card = S.card-1 := by rw [card_sdiff_of_subset hsub,card_singleton]
    have ht := wow199_one_tough_of_not_traceable G hconn hκ hno (S \ {x.1})
      (card_pos.mp (by omega))
    have hl := restore_component_loss G S {x.1} hsub
    rw [singleton_biUnion,he] at hl
    change 2 ≤ (compNbhd G S x.1).card
    omega
  let D (c : H.ConnectedComponent) := univ.filter fun u =>
    ∃ hu : u ∉ S, H.connectedComponentMk ⟨u,hu⟩ = c
  have hD : ∀ c u, u ∈ D c ↔ ∃ hu : u ∉ S, H.connectedComponentMk ⟨u,hu⟩ = c := by
    intro c u; simp [D]
  have hcl : ∀ c, G.IsClique (D c : Set α) := by
    intro c u hu v hv huv
    exact (wow199_boundary_attachments G hconn hκ hk S hs he c).1
      ((hD _ _).mp hu) ((hD _ _).mp hv) huv
  let F := fun x : ↥S => (M x).filter fun c => ∀ u ∈ D c, G.Adj x.1 u
  have hw := clique_incidence_bound G hκ S D hD hcl
  obtain ⟨a,b,N,hab,hN,hfull,hham⟩ :=
    hrows.protected_cycle hmin F (fun _ => filter_subset _ _) hw
  apply hno
  refine lift_two (by omega : 3 ≤ 2*k) D ?_ hcl ?_ ?_ ?_ a b hab N ?_ hham
  · intro c
    obtain ⟨v,hv⟩ := Quot.exists_rep c
    exact ⟨v.1,(hD _ _).mpr ⟨v.2,hv⟩⟩
  · intro c
    exact Finset.disjoint_left.mpr fun u hu => ((hD _ _).mp hu).choose
  · intro c d hcd
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨_,h1⟩ := (hD _ _).mp hu
    obtain ⟨_,h2⟩ := (hD _ _).mp hv
    exact hcd (h1.symm.trans h2)
  · intro u hu
    exact ⟨_,(hD _ _).mpr ⟨hu,rfl⟩⟩
  · intro x c hcx
    obtain ⟨u,hu,ha⟩ := mem_compNbhd.mp (hN x hcx)
    exact ⟨⟨u.1,(hD _ _).mpr ⟨u.2,hu⟩,ha⟩,fun hxa hxb =>
      (mem_filter.mp (hfull x hxa hxb hcx)).2⟩

omit hs he in
/-- Non-traceability would force a strict component inequality already
at |S| = 2κ. -/
theorem wow199_strict_of_large_cut_of_not_traceable (hno : ¬ HasHamiltonianPath G)
    (hle : 2*vertexConnectivity G ≤ S.card) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent < S.card := by
  rcases hle.eq_or_lt with heq|hlt
  · have := wow199_one_tough_of_not_traceable G hconn hκ hno S (card_pos.mp (by omega))
    by_contra! hn
    exact hno (wow199_traceable_of_boundary_equality G hconn hκ hk S heq.symm (by omega))
  · exact wow199_large_cut_strict G hconn hκ hk S hlt

end WOW199
