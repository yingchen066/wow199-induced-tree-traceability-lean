/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TreeTouch
public import WOW199.WeightedCut

/-!
# Counting the maximum induced tree orders of separated components
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {S T C : Finset α} {x : α}

theorem attain_induced_tree (G : SimpleGraph α) (C : Finset α)
    (hc : (G.induce (C : Set α)).Connected) :
    ∃ T : Finset α, T ⊆ C ∧ T.card = largestInducedTreeSize (G.induce (C : Set α)) ∧
      (G.induce (T : Set α)).IsTree := by
  let H := G.induce (C : Set α)
  let F := {n : ℕ | ∃ t : Finset ↥(C : Set α), t.card = n ∧ (H.induce (t : Set _)).IsTree}
  obtain ⟨v⟩ := hc.nonempty
  have hne : F.Nonempty := ⟨1,{v},card_singleton _,isTree_induce_singleton _ _⟩
  have hbd : BddAbove F := ⟨Fintype.card ↥(C : Set α),by
    rintro _ ⟨t,rfl,_⟩; exact card_le_univ t⟩
  obtain ⟨t,he,ht⟩ := Nat.sSup_mem hne hbd
  let U := t.image Subtype.val
  have hsub : U ⊆ C := by
    intro u hu
    obtain ⟨b,_,rfl⟩ := mem_image.mp hu
    exact b.2
  have hu (u : ↥(U : Set α)) : (⟨u.1,hsub u.2⟩ : ↥(C : Set α)) ∈ t := by
    obtain ⟨b,hb,eb⟩ := mem_image.mp u.2
    exact (show b = ⟨u.1,hsub u.2⟩ from Subtype.ext eb) ▸ hb
  let iso : H.induce (t : Set _) ≃g G.induce (U : Set α) :=
    { toFun := fun b => ⟨b.val.val,mem_image.mpr ⟨_,b.2,rfl⟩⟩
      invFun := fun a => ⟨_,hu a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨U,hsub,(card_image_of_injective t Subtype.val_injective).trans he,
    iso.isTree_iff.mp ht⟩

variable [Fintype α] {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}

/-- Half the order of the tree, rounded up, plus every additional
step before its first contact. The number of steps is measured
inside the component after leaving the root. -/
theorem compBranchWeight_distance (hx : x ∈ S) (h : c ∈ compNbhd G S x)
    (hs : T ⊆ cutPart G S c) (ht : (G.induce (T : Set α)).IsTree)
    (d : ℕ) (hd : ∀ L, ToTree G (cutPart G S c) T x L → d+1 ≤ L.length) :
    (T.card+1)/2 + d ≤ compBranchWeight G S x c := by
  obtain ⟨u,hu,e⟩ := mem_compNbhd.mp h
  have hv : u.val ∈ cutPart G S c := mem_cutPart.mpr ⟨u.2,hu⟩
  have hn : x ∉ cutPart G S c := fun h => (mem_cutPart.mp h).choose hx
  obtain ⟨L,hl,hm⟩ := ToTree.shortest (ToTree.exists_of_connected
    (cutPart_connected _ _ _) hs ht hv e)
  obtain ⟨A,ha,hA,hT⟩ := ToTree.attach ht hs hn hl hm
  have he := hd L hl
  apply le_trans (show (T.card+1)/2+d ≤ A.card by omega)
  unfold compBranchWeight
  apply le_csSup
  · refine ⟨Fintype.card α,?_⟩
    rintro n ⟨B,rfl,_⟩
    exact card_le_univ _
  · exact ⟨A,rfl,fun _ h => mem_cutPart.mp (ha h),hT⟩

noncomputable def componentTreeSize (G : SimpleGraph α) (S : Finset α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) : ℕ :=
  largestInducedTreeSize (G.induce (cutPart G S c : Set α))

theorem componentTreeSize_pos (G : SimpleGraph α) (S : Finset α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    1 ≤ componentTreeSize G S c := by
  obtain ⟨v⟩ := (cutPart_connected G S c).nonempty
  exact (card_singleton v).symm.trans_le (card_le_largestInducedTreeSize
    (isTree_induce_singleton (G.induce (cutPart G S c : Set α)) v))

theorem compBranchWeight_half (hx : x ∈ S) (h : c ∈ compNbhd G S x) :
    (componentTreeSize G S c+1)/2 ≤ compBranchWeight G S x c := by
  obtain ⟨T,hs,he,ht⟩ := attain_induced_tree _ _ (cutPart_connected G S c)
  unfold componentTreeSize
  rw [← he]
  apply compBranchWeight_distance hx h hs ht 0
  intro L hl
  cases L with
  | nil => exact ((mem_cutPart.mp (hs hl.2.2)).choose hx).elim
  | cons => simp

variable [Nontrivial α]

theorem wow199_component_tree_sum (G : SimpleGraph α) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (S : Finset α)
    [Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent]
    (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    (∑ c, (componentTreeSize G S c + 1)/2) ≤ S.card + 1 :=
  wow199_weighted_cut _ hc ht hk S hsep _ fun _ hx _ h => compBranchWeight_half hx h

theorem wow199_component_tree_budget (G : SimpleGraph α) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (S : Finset α)
    [Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent]
    (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    let m := Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent
    (∑ c, componentTreeSize G S c) +
      (univ.filter (fun c => componentTreeSize G S c % 2 = 1)).card ≤ 2*(S.card+1) ∧
    ∀ c, componentTreeSize G S c + 2*m ≤ 2*S.card + 4 := by
  intro m
  let F c := (componentTreeSize G S c + 1)/2
  have h : (∑ c, F c) ≤ S.card+1 := wow199_component_tree_sum G hc ht hk S hsep
  constructor
  · rw [card_filter,← sum_add_distrib]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 h)
    rw [mul_sum]
    refine sum_le_sum fun c _ => ?_
    unfold F
    split <;> omega
  · intro c
    have he : (univ.erase c).card + 1 = m := by
      unfold m
      rw [card_erase_add_one (mem_univ _),card_univ,Nat.card_eq_fintype_card]
    have h1 : ∑ _v ∈ univ.erase c, 1 ≤ ∑ v ∈ univ.erase c, F v := by
      refine sum_le_sum fun v _ => ?_
      have := componentTreeSize_pos G S v
      unfold F
      omega
    simp only [sum_const,smul_eq_mul,mul_one] at h1
    rw [← add_sum_erase _ F (mem_univ c)] at h
    change (componentTreeSize G S c + 1)/2 + _ ≤ _ at h
    omega

end WOW199
