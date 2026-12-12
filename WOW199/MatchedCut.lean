/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.WeightedCut
public import WOW199.EntranceMatching

/-!
# Matching paths at arbitrary separating sets

After enlarging a separating set without increasing its size minus
the number of components, give every component a different neighboring
cut vertex. The number of components for which that assignment does
not yield a spanning path is at most the difference.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Count every component once, the selected non-cliques twice, and
the selected non-cliques with no small branch three times. -/
theorem wow199_nonclique_budget (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (S : Finset α)
    (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (B D : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hn : ∀ c ∈ B, ¬ G.IsClique (cutPart G S c : Set α)) (hd : D ⊆ B)
    (hb : ∀ c ∈ D, ∀ x ∈ S, c ∈ compNbhd G S x → 3 ≤ compBranchWeight G S x c) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent + B.card + D.card ≤ S.card + 1 := by
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let w := fun c => 1 + (if c ∈ B then 1 else 0) + (if c ∈ D then 1 else 0)
  have hw : ∀ x ∈ S, ∀ c ∈ compNbhd G S x, w c ≤ compBranchWeight G S x c := by
    intro x hx c hc
    by_cases hcd : c ∈ D
    · simpa only [w,hcd,hd hcd,↓reduceIte] using hb c hcd x hx hc
    rw [show w c = 1 + (if c ∈ B then 1 else 0) from by simp [w,hcd]]
    split
    · rename_i hcb
      by_contra! h
      have ht := Equality.branch_one_complete hx hc (by omega)
      exact hn c hcb fun _ hu _ hv hne => ht.1 (mem_cutPart.mp hu) (mem_cutPart.mp hv) hne
    · exact Equality.branch_one hc
  have hh := wow199_weighted_cut G hconn hκ hk S hsep w hw
  rw [Nat.card_eq_fintype_card]
  simpa only [w,sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ,sum_boole,
    Nat.cast_id,filter_mem_eq_inter,univ_inter] using hh

/-- Spanning the component from a specified vertex of the separator. -/
def EntranceFrom (G : SimpleGraph α) (S : Finset α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) (x : α) :=
  ∃ (P : List α) (hp : P ≠ []), P.Nodup ∧ P.IsChain G.Adj ∧
    (∀ v, v ∈ P ↔ v ∈ cutPart G S c) ∧ G.Adj x (P.head hp)

omit [Nontrivial α] in
lemma entranceFrom_clique {G : SimpleGraph α} {S : Finset α}
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent} {x : α}
    (hcl : G.IsClique (cutPart G S c : Set α)) (hx : x ∈ cutNeighbors G S c) :
    EntranceFrom G S c x := by
  obtain ⟨v,hv,ha⟩ := mem_compNbhd.mp (mem_cutNeighbors.mp hx).2
  obtain ⟨L,hl,hnd,hch,hmem,hhead⟩ :=
    ak3_clique_ham_start hcl (mem_cutPart.mpr ⟨v.2,hv⟩)
  exact ⟨L,hl,hnd,hch,hmem,hhead.symm ▸ ha⟩


/-- All but at most half the available difference (rounded up) have
some accessible spanning path. This bound does not prescribe simultaneous
entrances. -/
theorem wow199_few_inaccessible (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (S : Finset α)
    (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hstable : ∀ c, NoCutVertexOn G (cutPart G S c)) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent +
      2 * Nat.card {c // ¬ ∃ x ∈ S, EntranceFrom G S c x} ≤ S.card + 1 := by
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let D := univ.filter fun c => ¬ ∃ x ∈ S, EntranceFrom G S c x
  have hd : Nat.card {c // ¬ ∃ x ∈ S, EntranceFrom G S c x} = D.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [hd,two_mul,← add_assoc]
  apply wow199_nonclique_budget G hconn hκ hk S hsep D D _ Subset.rfl
  · intro c hc x hx hxc
    by_contra! h
    exact (mem_filter.mp hc).2 ⟨x,hx,cutPart_chain_of_branch (hstable c) hx hxc (by omega)⟩
  · intro c hc hcl
    obtain ⟨x,hx⟩ := card_pos.mp
      (Nat.lt_of_lt_of_le (by omega : 0 < vertexConnectivity G) (tight_column_degree G S hsep c))
    exact (mem_filter.mp hc).2 ⟨x.1,x.2,entranceFrom_clique hcl
      (mem_cutNeighbors.mpr ⟨x.2,(mem_filter.mp hx).2⟩)⟩

/-- Under the component inequalities for 1-toughness, reserve distinct
neighbors for all components. The possible exceptions for spanning
paths are all non-cliques and their number is at most the cut size
minus the number of components. -/
theorem wow199_matched_stable_cut (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G)
    (ht : ∀ R : Finset α, R.Nonempty →
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent ≤ R.card)
    (S : Finset α) (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hstable : ∀ c, NoCutVertexOn G (cutPart G S c)) :
    ∃ f : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → α,
      Function.Injective f ∧ (∀ c, f c ∈ cutNeighbors G S c) ∧
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent +
        Nat.card {c // ¬ EntranceFrom G S c (f c)} ≤ S.card := by
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let B := univ.filter fun c => ¬ G.IsClique (cutPart G S c : Set α)
  have hn : ∀ c ∈ B, ¬ G.IsClique (cutPart G S c : Set α) := fun _ h => (mem_filter.mp h).2
  have bound := wow199_nonclique_budget G hconn hκ hk S hsep B ∅ hn (empty_subset _)
    (by simp)
  rw [card_empty,add_zero] at bound
  obtain ⟨d,x,hx,hpath⟩ : ∃ d, ∃ x ∈ cutNeighbors G S d,
      Nat.card H.ConnectedComponent + B.card ≤ S.card ∨
        (d ∈ B ∧ EntranceFrom G S d x) := by
    by_cases hle : Nat.card H.ConnectedComponent + B.card ≤ S.card
    · obtain ⟨d⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card H.ConnectedComponent by
        rw [← Nat.card_eq_fintype_card]; exact Nat.lt_of_lt_of_le (by decide) hsep)
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by omega : 0 < vertexConnectivity G)
        (tight_column_degree G S hsep d))
      exact ⟨d,x.1,mem_cutNeighbors.mpr ⟨x.2,(mem_filter.mp hx).2⟩,.inl hle⟩
    by_contra! hh
    have he := wow199_nonclique_budget G hconn hκ hk S hsep B B hn Subset.rfl (by
      intro c hc x hx hxc
      by_contra! h
      have hp : EntranceFrom G S c x := cutPart_chain_of_branch (hstable c) hx hxc (by omega)
      exact (hh c x (mem_cutNeighbors.mpr ⟨hx,hxc⟩)).2 hc hp)
    change Nat.card H.ConnectedComponent + B.card + B.card ≤ S.card + 1 at he
    obtain ⟨d⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card H.ConnectedComponent by
      rw [← Nat.card_eq_fintype_card]; exact Nat.lt_of_lt_of_le (by decide) hsep)
    obtain ⟨x,_⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by omega : 0 < vertexConnectivity G)
      (tight_column_degree G S hsep d))
    have hs : Nat.card H.ConnectedComponent ≤ S.card := ht S ⟨x.1,x.2⟩
    omega
  obtain ⟨f,hf,hfd,hm⟩ := cut_matching_through hconn ht hsep d x hx
  refine ⟨f,hf,hm,?_⟩
  let E := univ.filter fun c => ¬ EntranceFrom G S c (f c)
  have he : Nat.card {c // ¬ EntranceFrom G S c (f c)} = E.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [he]
  have hs : E ⊆ B := by
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _,fun hcl =>
      (mem_filter.mp hc).2 (entranceFrom_clique hcl (hm c))⟩
  rcases hpath with hle|⟨hd,hp⟩
  · exact (Nat.add_le_add_left (card_le_card hs) _).trans hle
  have hlt : E.card < B.card := card_lt_card ⟨hs,fun h => (mem_filter.mp (h hd)).2
    (by rw [hfd]; exact hp)⟩
  omega

end WOW199
