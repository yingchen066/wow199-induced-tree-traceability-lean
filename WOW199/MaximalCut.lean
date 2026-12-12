/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.AlphaK3Subcases
public import WOW199.BoundaryCut

/-!
# Paths in components of a maximal equality cut

At a maximal equality cut of a 1-tough graph, no remaining component
has a cut vertex. A branch bound at a single outside vertex then gives
a spanning path in the component starting next to that vertex.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The vertices of a component after deleting S, in the original vertex type. -/
noncomputable def cutPart (G : SimpleGraph α) (S : Finset α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) : Finset α :=
  univ.filter fun v => ∃ hv : v ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v,hv⟩ = c

@[simp] lemma mem_cutPart {G : SimpleGraph α} {S : Finset α}
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent} {v : α} :
    v ∈ cutPart G S c ↔ ∃ hv : v ∉ S,
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v,hv⟩ = c := by
  simp [cutPart]

/-- If deleting one more vertex always leaves at most as many components
as the original deletion, every remaining component has no cut vertex. -/
theorem cutPart_no_cut_vertex (G : SimpleGraph α) (S : Finset α)
    (hstep : ∀ z ∉ S, Nat.card (G.induce (((insert z S : Finset α) : Set α)ᶜ)).ConnectedComponent ≤
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    NoCutVertexOn G (cutPart G S c) := by
  intro z hz K hK hzk hne hsep b hb
  by_contra hout
  obtain ⟨hzs,hzc⟩ := mem_cutPart.mp hz
  obtain ⟨hbs,hbc⟩ := mem_cutPart.mp hb
  have hbz : b ≠ z := fun he => hout (mem_insert.mpr (.inl he))
  have hbk : b ∉ K := fun h => hout (mem_insert_of_mem h)
  let R := insert z S
  let H := G.induce ((S : Set α)ᶜ)
  let J := G.induce ((R : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let : Finite J.ConnectedComponent := Finite.of_surjective J.connectedComponentMk Quot.exists_rep
  let : Fintype J.ConnectedComponent := Fintype.ofFinite _
  let old := fun v : ↥((R : Set α)ᶜ) =>
    H.connectedComponentMk ⟨v.1,fun h => v.2 (mem_insert_of_mem h)⟩
  let label := fun v : ↥((R : Set α)ᶜ) => if v.1 ∈ K then none else some (old v)
  have hedge (u v : ↥((R : Set α)ᶜ)) (huv : J.Adj u v) : old u = old v :=
    ConnectedComponent.sound (show H.Adj ⟨u.1,_⟩ ⟨v.1,_⟩ from huv).reachable
  have hclosed (u v : ↥((R : Set α)ᶜ)) (huv : J.Adj u v) (hu : u.1 ∈ K) : v.1 ∈ K := by
    have he : old u = c := (mem_cutPart.mp (hK hu)).choose_spec
    have hv : v.1 ∈ cutPart G S c := mem_cutPart.mpr
      ⟨fun h => v.2 (mem_insert_of_mem h),(hedge u v huv).symm.trans he⟩
    exact (hsep u.1 hu v.1 hv huv).resolve_right fun h => v.2 (mem_insert.mpr (.inl h))
  have hwalk : ∀ {u v}, J.Walk u v → label u = label v := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons u w v h _ ih =>
      have he : u.1 ∈ K ↔ w.1 ∈ K := ⟨hclosed _ _ h,hclosed _ _ h.symm⟩
      exact Eq.trans (by simp only [label,he,hedge _ _ h] : label u = label w) ih
  let g : J.ConnectedComponent → Option H.ConnectedComponent :=
    ConnectedComponent.lift label (fun _ _ p _ => hwalk p)
  have hsur : Function.Surjective g := by
    intro d
    cases d with
    | none =>
      obtain ⟨u,hu⟩ := hne
      have hur : u ∉ R := by
        rw [show R = insert z S by rfl,mem_insert]
        exact not_or.mpr ⟨fun h => hzk (h ▸ hu),(mem_cutPart.mp (hK hu)).choose⟩
      exact ⟨J.connectedComponentMk ⟨u,hur⟩,ite_eq_left hu⟩
    | some d =>
      by_cases hd : d = c
      · subst d
        have hbr : b ∉ R := by simp [R,hbs,hbz]
        refine ⟨J.connectedComponentMk ⟨b,hbr⟩,?_⟩
        change label _ = _
        exact (ite_eq_right hbk).trans (congrArg some hbc)
      obtain ⟨v,rfl⟩ := Quot.exists_rep d
      have hvz : v.1 ≠ z := by
        intro he
        exact hd ((congrArg H.connectedComponentMk (Subtype.ext he)).trans hzc)
      have hvk : v.1 ∉ K := fun hv => hd (mem_cutPart.mp (hK hv)).choose_spec
      have hvr : v.1 ∉ R := not_or.mpr ⟨hvz,v.2⟩ ∘ mem_insert.mp
      exact ⟨J.connectedComponentMk ⟨v.1,hvr⟩,ite_eq_right hvk⟩
  have hl := Fintype.card_le_of_surjective _ hsur
  rw [Fintype.card_option] at hl
  have hs : Nat.card J.ConnectedComponent ≤ Nat.card H.ConnectedComponent := hstep z hzs
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hs
  omega


lemma cutPart_connected (G : SimpleGraph α) (S : Finset α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    (G.induce (cutPart G S c : Set α)).Connected := by
  let H := G.induce ((S : Set α)ᶜ)
  let D := cutPart G S c
  obtain ⟨v,hv⟩ := Quot.exists_rep c
  let : Nonempty ↥(D : Set α) := ⟨⟨v.1,mem_cutPart.mpr ⟨v.2,hv⟩⟩⟩
  constructor
  intro a b
  obtain ⟨ha,he⟩ := mem_cutPart.mp a.2
  obtain ⟨hb,he'⟩ := mem_cutPart.mp b.2
  obtain ⟨p⟩ := ConnectedComponent.exact (he.trans he'.symm)
  have lift : ∀ {u w : ↥((S : Set α)ᶜ)}, H.Walk u w → ∀ h : H.connectedComponentMk u = c,
      ∃ hw : w.1 ∈ D, (G.induce (D : Set α)).Reachable
        ⟨u.1,mem_cutPart.mpr ⟨u.2,h⟩⟩ ⟨w.1,hw⟩ := by
    intro u w q
    induction q with
    | nil => exact fun h => ⟨mem_cutPart.mpr ⟨_,h⟩, Reachable.refl _⟩
    | @cons u t w hut _ ih =>
      intro h
      have ht := (ConnectedComponent.sound hut.reachable).symm.trans h
      obtain ⟨hw,hr⟩ := ih ht
      exact ⟨hw,(Adj.reachable (show (G.induce (D : Set α)).Adj
        ⟨u.1,mem_cutPart.mpr ⟨u.2,h⟩⟩ ⟨t.1,mem_cutPart.mpr ⟨t.2,ht⟩⟩ from hut)).trans hr⟩
  exact (lift p he).choose_spec

/-- Turn a local branch weight estimate into a spanning path with an
entrance from the specified cut vertex. -/
theorem cutPart_chain_of_branch {G : SimpleGraph α} {S : Finset α}
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (hs : NoCutVertexOn G (cutPart G S c))
    {x : α} (hx : x ∈ S) (hc : c ∈ compNbhd G S x)
    (hb : compBranchWeight G S x c ≤ 2) :
    ∃ (P : List α) (hp : P ≠ []), P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ v, v ∈ P ↔ v ∈ cutPart G S c) ∧ G.Adj x (P.head hp) := by
  obtain ⟨v,hv,ha⟩ := mem_compNbhd.mp hc
  apply chain_of_branch_le_two (cutPart_connected G S c) hs
    (fun h => (mem_cutPart.mp h).choose hx) ⟨v.1,mem_cutPart.mpr ⟨v.2,hv⟩,ha⟩
  intro T ht htree
  exact (Equality.branch_le (c := c) T (fun _ h => mem_cutPart.mp (ht h)) htree).trans hb

/-- Enlarge an arbitrary deletion without increasing the difference
between its size and the number of components, until every remaining
component has no cut vertex. No connectivity or tree hypothesis is used. -/
theorem exists_stable_cut (G : SimpleGraph α) (R : Finset α) :
    ∃ S : Finset α, R ⊆ S ∧
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent + S.card ≤
        Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent + R.card ∧
      ∀ c, NoCutVertexOn G (cutPart G S c) := by
  let n := fun T : Finset α => Nat.card (G.induce ((T : Set α)ᶜ)).ConnectedComponent
  let A := univ.filter fun S : Finset α => R ⊆ S ∧ n R + S.card ≤ n S + R.card
  obtain ⟨S,hS,hmax⟩ := exists_max_image A Finset.card
    ⟨R,mem_filter.mpr ⟨mem_univ _,Subset.rfl,le_rfl⟩⟩
  obtain ⟨hrs,hs⟩ := (mem_filter.mp hS).2
  refine ⟨S,hrs,hs,cutPart_no_cut_vertex G S ?_⟩
  intro z hz
  change n (insert z S) ≤ n S
  by_contra! hn
  have hc := card_insert_of_notMem hz
  have ha : insert z S ∈ A := mem_filter.mpr ⟨mem_univ _,
    hrs.trans (subset_insert _ _),by omega⟩
  have := hmax _ ha
  omega

variable [Nontrivial α]

/-- Every equality cut of size at least two in a putative counterexample
extends to one whose components have spanning paths accessible from S.
Any incidence in a row of degree at least κ permits such a path. -/
theorem wow199_maximal_equality_paths (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (hno : ¬ HasHamiltonianPath G)
    (R : Finset α) (hr : 2 ≤ R.card)
    (he : Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent = R.card) :
    ∃ S : Finset α, R ⊆ S ∧ S.card < 2*vertexConnectivity G ∧
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card ∧
      ∀ c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent,
        NoCutVertexOn G (cutPart G S c) ∧
        (∃ x ∈ S, vertexConnectivity G ≤ (compNbhd G S x).card ∧ c ∈ compNbhd G S x) ∧
        ∀ x ∈ S, vertexConnectivity G ≤ (compNbhd G S x).card → c ∈ compNbhd G S x →
          ∃ (P : List α) (hp : P ≠ []), P.Nodup ∧ P.IsChain G.Adj ∧
            (∀ v, v ∈ P ↔ v ∈ cutPart G S c) ∧ G.Adj x (P.head hp) := by
  obtain ⟨S,hrs,hgain,hstable⟩ := exists_stable_cut G R
  have hs2 := hr.trans (card_le_card hrs)
  have ht := wow199_one_tough_of_not_traceable G hconn hκ hno S (card_pos.mp (by omega))
  have hs : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card := by omega
  have hlt : S.card < 2*vertexConnectivity G := lt_of_not_ge fun h =>
    (wow199_strict_of_large_cut_of_not_traceable G hconn hκ hk S hno h).ne hs
  refine ⟨S,hrs,hlt,hs,fun c => ?_⟩
  have hv := hstable c
  obtain ⟨x,hx,hd,hc,_⟩ := wow199_equality_cut_branch G hconn hκ hk S hs2 hs c
  refine ⟨hv,⟨x,hx,hd,hc⟩,fun v hvs hdeg hvc => cutPart_chain_of_branch hv hvs hvc ?_⟩
  have := Equality.branch_room hκ hvs hvc
  omega

end WOW199
