/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Hall.Finite
public import WOW199.MaximalCut

/-!
# Giving each component a different entrance

In a 1-tough graph, every nonempty proper family of components
has strictly more neighbors than members. Hall's theorem still works
after prescribing one contact. We use it for the possible non-clique
component after enlarging an equality cut.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {S : Finset α}

noncomputable def cutNeighbors (G : SimpleGraph α) (S : Finset α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :=
  S.filter fun x => c ∈ compNbhd G S x

omit [Nontrivial α] [DecidableEq α] in
@[simp] lemma mem_cutNeighbors {x : α}
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent} :
    x ∈ cutNeighbors G S c ↔ x ∈ S ∧ c ∈ compNbhd G S x := mem_filter

/-- Strict Hall inequality for a proper nonempty subfamily of components. -/
lemma cutNeighbors_strict (hconn : G.Connected)
    (ht : ∀ R : Finset α, R.Nonempty →
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent ≤ R.card)
    (hs : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (U : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hu : U.Nonempty) {d : (G.induce ((S : Set α)ᶜ)).ConnectedComponent} (hd : d ∉ U) :
    U.card < (U.biUnion (cutNeighbors G S)).card := by
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let T := U.biUnion (cutNeighbors G S)
  have hsub : T ⊆ S := by
    intro v hv
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hv
    exact (mem_cutNeighbors.mp h).1
  have hne : T.Nonempty := by
    obtain ⟨c,hc⟩ := hu
    have hh := (one_le_vertexConnectivity_of_connected hconn).trans (tight_column_degree G S hs c)
    obtain ⟨x,hx⟩ := card_pos.mp hh
    exact ⟨x.1,mem_biUnion.mpr ⟨c,hc,mem_cutNeighbors.mpr ⟨x.2,(mem_filter.mp hx).2⟩⟩⟩
  let W := S \ T
  let B := W.biUnion (compNbhd G S)
  have hdis : Disjoint U B := by
    apply Finset.disjoint_left.mpr
    intro c hc hb
    obtain ⟨x,hx,hxc⟩ := mem_biUnion.mp hb
    obtain ⟨hxs,hxt⟩ := mem_sdiff.mp hx
    exact hxt (mem_biUnion.mpr ⟨c,hc,mem_cutNeighbors.mpr ⟨hxs,hxc⟩⟩)
  have h₁ := card_le_univ (U ∪ B)
  rw [card_union_of_disjoint hdis,← Nat.card_eq_fintype_card] at h₁
  have h₂ := card_le_univ (insert d U)
  rw [card_insert_of_notMem hd,← Nat.card_eq_fintype_card] at h₂
  have hl := restore_component_loss G S W sdiff_subset
  have heq : S \ W = T := by
    ext x
    simp only [W,mem_sdiff,not_and,not_not]
    exact ⟨fun h => h.2 h.1,fun h => ⟨hsub h,fun _ => h⟩⟩
  rw [heq] at hl
  have := ht T hne
  change U.card < T.card
  have hle : U.card + max 1 B.card ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
    rcases max_choice 1 B.card with h|h
    · rw [h]; exact h₂
    · rw [h]; exact h₁
  change Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent + 1 ≤ _ + max 1 B.card at hl
  exact Nat.lt_of_succ_le (Nat.le_of_add_le_add_right
    (calc
      U.card + 1 + max 1 B.card = U.card + max 1 B.card + 1 := Nat.add_right_comm _ _ _
      _ ≤ _ := (Nat.add_le_add_right hle 1).trans hl
      _ ≤ _ := Nat.add_le_add_right this _))

/-- Prescribe any single incidence and assign different cut vertices
to all components, with no assumption on the internal component graphs. -/
theorem cut_matching_through (hconn : G.Connected)
    (ht : ∀ R : Finset α, R.Nonempty →
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent ≤ R.card)
    (hs : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (d : (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (x : α) (hx : x ∈ cutNeighbors G S d) :
    ∃ f : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → α,
      Function.Injective f ∧ f d = x ∧ ∀ c, f c ∈ cutNeighbors G S c := by
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let N := fun c => if c = d then {x} else cutNeighbors G S c
  have hall : ∀ U : Finset H.ConnectedComponent, U.card ≤ (U.biUnion N).card := by
    intro U
    by_cases hu : (U.erase d).Nonempty
    · have hsub : (U.erase d).biUnion (cutNeighbors G S) ⊆ U.biUnion N := by
        intro v hv
        obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hv
        exact mem_biUnion.mpr ⟨c,mem_of_mem_erase hc,by simpa [N,(mem_erase.mp hc).1] using hvc⟩
      have hh := (cutNeighbors_strict hconn ht hs _ hu (notMem_erase d _)).trans_le
        (card_le_card hsub)
      have := card_le_card (show U ⊆ insert d (U.erase d) from by
        intro c hc
        exact mem_insert.mpr (or_iff_not_imp_left.mpr fun h => mem_erase.mpr ⟨h,hc⟩))
      have := card_insert_le d (U.erase d)
      omega
    · by_cases hd : d ∈ U
      · have he := insert_erase hd
        rw [not_nonempty_iff_eq_empty.mp hu] at he
        rw [← he]
        simp [N]
      · rw [erase_eq_of_notMem hd] at hu
        simp [not_nonempty_iff_eq_empty.mp hu]
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have he : f d = x := by simpa [N] using hm d
  refine ⟨f,hf,he,fun c => ?_⟩
  by_cases hc : c = d
  · rw [hc,he]; exact hx
  · simpa [N,hc] using hm c

def HasEntrances (G : SimpleGraph α) (S : Finset α)
    (f : (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≃ ↥S) :=
  ∀ c, ∃ (P : List α) (hp : P ≠ []), P.Nodup ∧ P.IsChain G.Adj ∧
    (∀ v, v ∈ P ↔ v ∈ cutPart G S c) ∧ G.Adj (f c).1 (P.head hp)

/-- A chosen exceptional column may use any one accessible entrance. -/
theorem match_entrances (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (S : Finset α) (hs2 : 2 ≤ S.card)
    (hs : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card)
    (d : (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hd : ∀ c, c ≠ d → G.IsClique (cutPart G S c : Set α))
    {x : α} (hx : x ∈ S) (hxd : d ∈ compNbhd G S x)
    (hp : ∃ (P : List α) (hp : P ≠ []), P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ v, v ∈ P ↔ v ∈ cutPart G S d) ∧ G.Adj x (P.head hp)) :
    ∃ f : (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≃ ↥S,
      (f d).val = x ∧ HasEntrances G S f := by
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hn : Fintype.card H.ConnectedComponent = S.card := by
    rw [← Nat.card_eq_fintype_card]; exact hs
  obtain ⟨g,hg,hgd,hm⟩ := cut_matching_through hconn
    (wow199_one_tough_of_not_traceable G hconn hκ hno) (by omega) d x
    (mem_cutNeighbors.mpr ⟨hx,hxd⟩)
  let j := fun c => (⟨g c,(mem_cutNeighbors.mp (hm c)).1⟩ : ↥S)
  have hj : Function.Injective j := fun _ _ h => hg (congrArg Subtype.val h)
  let f := Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card j).mpr
    ⟨hj,by rw [Fintype.card_coe]; exact hn⟩)
  refine ⟨f,hgd,fun c => ?_⟩
  change ∃ (P : List α) (hp : P ≠ []), P.Nodup ∧ P.IsChain G.Adj ∧
    (∀ v, v ∈ P ↔ v ∈ cutPart G S c) ∧ G.Adj (g c) (P.head hp)
  by_cases hc : c = d
  · rw [hc,hgd]
    exact hp
  obtain ⟨v,hv,ha⟩ := mem_compNbhd.mp (mem_cutNeighbors.mp (hm c)).2
  obtain ⟨L,hl,hnd,hch,hmem,hhead⟩ :=
    ak3_clique_ham_start (hd c hc) (mem_cutPart.mpr ⟨v.2,hv⟩)
  exact ⟨L,hl,hnd,hch,hmem,hhead.symm ▸ ha⟩

/-- After enlarging an equality cut, the components admit simultaneous
spanning paths with pairwise distinct entrances exhausting the cut. -/
theorem wow199_distinct_entrances (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (hno : ¬ HasHamiltonianPath G)
    (R : Finset α) (hr : 2 ≤ R.card)
    (he : Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent = R.card) :
    ∃ S : Finset α, R ⊆ S ∧ S.card < 2*vertexConnectivity G ∧
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card ∧
      ∃ f : (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≃ ↥S, HasEntrances G S f := by
  obtain ⟨S,hrs,hlt,hs,hpaths⟩ := wow199_maximal_equality_paths G hconn hκ hk hno R hr he
  have hs2 := hr.trans (card_le_card hrs)
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hn : Fintype.card H.ConnectedComponent = S.card := by
    rw [← Nat.card_eq_fintype_card]; exact hs
  obtain ⟨d,hd⟩ : ∃ d : H.ConnectedComponent, ∀ c, c ≠ d → G.IsClique (cutPart G S c : Set α) := by
    by_cases hex : ∃ d, ¬ HasCompleteAttachment G S d
    · obtain ⟨d,hd⟩ := hex
      refine ⟨d,fun c hc u hu v hv huv => ?_⟩
      have hh := (wow199_equality_cut_attachments G hconn hκ hk S hs2 hs c d hc).resolve_right hd
      exact hh.1 (mem_cutPart.mp hu) (mem_cutPart.mp hv) huv
    · push Not at hex
      obtain ⟨d⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card H.ConnectedComponent)
      exact ⟨d,fun c _ u hu v hv huv => (hex c).1 (mem_cutPart.mp hu) (mem_cutPart.mp hv) huv⟩
  obtain ⟨x,hx,hdeg,hxd⟩ := (hpaths d).2.1
  obtain ⟨f,_,hf⟩ := match_entrances G hconn hκ hno S hs2 hs d hd hx hxd
    ((hpaths d).2.2 x hx hdeg hxd)
  exact ⟨S,hrs,hlt,hs,f,hf⟩

end WOW199
