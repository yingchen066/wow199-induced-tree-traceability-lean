/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.VisitDeletion
public import WOW199.RegionIndep
public import WOW199.ChordalGeneralClosure

/-!
# The neighborhoods that remain after a cut

If the remaining graph needs more than |W| + 1 paths, completing any
nonsimplicial neighborhood must add an edge entirely outside W.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} {W : Finset α}

/-- The vertices with clique neighborhoods form an independent set. -/
def IndependentSimplicial (G : SimpleGraph α) : Prop :=
  G.IsIndepSet {x | G.IsClique {y | G.Adj x y}}

theorem HasSpanningWalks.outside_clique (h : HasSpanningWalks G)
    (hg : W.card + 2 ≤ pathCoverNumber (G.induce ((W : Set α)ᶜ)))
    (x : α) (hs : G.IsClique {v | G.Adj x v ∧ v ∉ W}) : G.IsClique {v | G.Adj x v} := by
  by_contra hn
  have hp := (localComplete_traceable_iff _ _).mpr (h _ hn)
  have he : (localComplete G x).induce ((W : Set α)ᶜ) = G.induce ((W : Set α)ᶜ) := by
    ext a b
    change (localComplete G x).Adj a.val b.val ↔ G.Adj a.val b.val
    refine ⟨fun e => e.2.elim id (fun hh => ?_),fun e => le_localComplete _ _ e⟩
    exact hs ⟨hh.1,a.2⟩ ⟨hh.2,b.2⟩ e.ne
  have := Region.cover_after_deletion hp W
  rw [he] at this
  omega

namespace Region
variable {C S : Finset α}

/-- If a nonsingleton component were a clique, its vertices would
be adjacent simplicial vertices of the entire graph. -/
theorem two_independent (s : Region G C S) (h : HasSpanningWalks G)
    (hi : IndependentSimplicial G) (hw : S ⊆ W) (hl : 2 ≤ C.card)
    (hg : W.card + 2 ≤ pathCoverNumber (G.induce ((W : Set α)ᶜ))) :
    2 ≤ (G.induce (C : Set α)).indepNum := by
  by_contra! hlt
  have hcl : G.IsClique (C : Set α) := by
    intro a ha b hb ne
    by_contra he
    let u : ↥(C : Set α) := ⟨a,ha⟩
    let v : ↥(C : Set α) := ⟨b,hb⟩
    have huv : u ≠ v := fun eq => ne (congrArg Subtype.val eq)
    have hp : (G.induce (C : Set α)).IsIndepSet (↑({u,v} : Finset _) : Set _) := by
      intro x hx y hy hne e
      rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
      · exact hne rfl
      · exact he (mem_singleton.mp hy ▸ e : (G.induce (C : Set α)).Adj u v)
      · exact he (mem_singleton.mp hx ▸ e.symm : (G.induce (C : Set α)).Adj u v)
      · exact hne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
    exact hlt.not_ge ((card_pair huv).symm.trans_le hp.card_le_indepNum)
  have simpC (x) (hx : x ∈ C) : G.IsClique {y | G.Adj x y} := by
    apply h.outside_clique hg
    have near (v) (hv : G.Adj x v ∧ v ∉ W) : v ∈ C :=
      (mem_union.mp (s.close x hx _ hv.1)).resolve_right fun hh => hv.2 (hw hh)
    exact fun _ ha _ hb ne => hcl (near _ ha) (near _ hb) ne
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hl
  exact hi (simpC a ha) (simpC b hb) ne (hcl ha hb ne)

end Region

namespace HasDoubleVisits

/-- In a counterexample of smallest order among graphs with the
double visits at a fixed upper bound on independence number, every
simplicial deletion leaves a traceable graph. -/
theorem simplicial_path [Nontrivial α] (h : HasDoubleVisits G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 1 ≤ vertexConnectivity G)
    (ho : vertexConnectivity G + 2 ≤ Fintype.card α)
    (hm : ∀ x : α, let H := G.induce ({x}ᶜ : Set α)
      H.Connected → largestInducedTreeSize H - 2 ≤ vertexConnectivity H →
      H.indepNum ≤ G.indepNum → HasDoubleVisits H → HasHamiltonianPath H)
    (x : α) (hx : G.IsClique {v | G.Adj x v}) :
    HasHamiltonianPath (G.induce ({x}ᶜ : Set α)) := by
  have hd := (Contract.delete_or_cut G x ho (by omega)).resolve_right fun e =>
    e.1.not_clique (by omega) hx
  by_contra hn
  exact hn (hm x (connected_of_one_le_vertexConnectivity (hk.trans hd))
    ((Nat.sub_le_sub_right (largestInducedTreeSize_induce_le G _) _).trans (ht.trans hd))
    (indepNum_induce_le G _) (h.delete hx hn))

end HasDoubleVisits

theorem independent_simplicial_of_deletions [Nontrivial α] (hc : G.Connected)
    (ho : vertexConnectivity G + 2 ≤ Fintype.card α) (hn : ¬HasHamiltonianPath G)
    (hs : ∀ x, G.IsClique {v | G.Adj x v} → HasHamiltonianPath (G.induce ({x}ᶜ : Set α))) :
    IndependentSimplicial G := by
  intro a ha b hb ne e
  have h := chordal_twin_simplicial_reduction G hc (by omega) ne e
    (fun _ _ h1 h2 h3 => ha h1 h2 h3) (fun _ _ h1 h2 h3 => hb h1 h2 h3)
  exact hn (h.2.2.2.2 (hs a ha))

end WOW199
