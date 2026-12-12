/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TreeReplacement

/-!
# Partition an induced tree into two sets attached to a new root

When a new vertex touches an induced tree, the tree can be colored
with two colors so that each color class induces a tree together with
the new vertex. During growth a new contact changes color, and every
other vertex keeps the color of its parent.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {x z a : α}
    {W T : Finset α}

def RootPartition (G : SimpleGraph α) (x : α) (W : Finset α) : Prop :=
  ∃ A B : Finset α, A ∪ B = W ∧ Disjoint A B ∧
    (G.induce ((insert x A : Finset α) : Set α)).IsTree ∧
    (G.induce ((insert x B : Finset α) : Set α)).IsTree

namespace RootPartition

private lemma init (e : G.Adj x a) : RootPartition G x {a} := by
  refine ⟨{a},∅,by simp,by simp,?_,?_⟩
  · exact isTree_induce_insert_of_unique_adj (isTree_induce_singleton G a) (by simp [e.ne])
      (mem_singleton_self _) e (fun _ h _ => mem_singleton.mp h)
  · simpa using isTree_induce_singleton G x

private lemma orient (h : RootPartition G x W) (ha : a ∈ W) :
    ∃ A B : Finset α, A ∪ B = W ∧ Disjoint A B ∧ a ∈ A ∧
      (G.induce ((insert x A : Finset α) : Set α)).IsTree ∧
      (G.induce ((insert x B : Finset α) : Set α)).IsTree := by
  obtain ⟨A,B,rfl,hd,ht,ht'⟩ := h
  rcases mem_union.mp ha with ha|ha
  · exact ⟨A,B,rfl,hd,ha,ht,ht'⟩
  · exact ⟨B,A,union_comm _ _,hd.symm,ha,ht',ht⟩

lemma grow (h : RootPartition G x W) (ha : a ∈ W) (hz : z ∉ W) (hne : z ≠ x)
    (e : G.Adj z a) (hu : ∀ u ∈ W, G.Adj z u → u = a) :
    RootPartition G x (insert z W) := by
  obtain ⟨A,B,rfl,hd,ha,ht,ht'⟩ := h.orient ha
  have hza : z ∉ A := fun h => hz (mem_union_left _ h)
  have hzb : z ∉ B := fun h => hz (mem_union_right _ h)
  by_cases hx : G.Adj z x
  · refine ⟨A,insert z B,by simp,disjoint_insert_right.mpr ⟨hza,hd⟩,ht,?_⟩
    rw [insert_comm]
    apply isTree_induce_insert_of_unique_adj ht' (by simp [hne,hzb]) (mem_insert_self _ _) hx
    intro u hv eu
    rcases mem_insert.mp hv with rfl|hb
    · rfl
    have he := hu u (mem_union_right _ hb) eu
    exact (disjoint_left.mp hd ha (he ▸ hb)).elim
  · refine ⟨insert z A,B,by simp,disjoint_insert_left.mpr ⟨hzb,hd⟩,?_,ht'⟩
    rw [insert_comm]
    apply isTree_induce_insert_of_unique_adj ht (by simp [hne,hza]) (mem_insert_of_mem ha) e
    intro u hv eu
    exact hu u (mem_union_left _ ((mem_insert.mp hv).resolve_left (fun he => hx (he ▸ eu)))) eu

theorem of_adjacent (ht : (G.induce (T : Set α)).IsTree) (hx : x ∉ T)
    (ha : a ∈ T) (e : G.Adj x a) : RootPartition G x T := by
  let β := ↥(T : Set α)
  let H := G.induce (T : Set α)
  let r : β := ⟨a,ha⟩
  let P := fun S : Finset β => r ∈ S ∧ (H.induce (S : Set β)).IsTree ∧
    RootPartition G x (S.image Subtype.val)
  have h0 : P {r} := ⟨mem_singleton_self _,isTree_induce_singleton _ _,
    by rw [image_singleton]; exact init e⟩
  obtain ⟨S,hs,hm⟩ := exists_max_image (univ.filter P) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_univ _,h0⟩⟩
  obtain ⟨hr,tw,hp⟩ := (mem_filter.mp hs).2
  suffices S.image Subtype.val = T by rwa [← this]
  apply Subset.antisymm
  · intro v hv
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    exact b.2
  intro v hv
  by_contra he
  have hb : (⟨v,hv⟩ : β) ∉ S := fun h => he (mem_image.mpr ⟨_,h,rfl⟩)
  obtain ⟨z,hz,u,hu,eu⟩ := TreeReplacement.boundary ht.connected hr hb
  have uniq := fun {b} (hb : b ∈ S) (eb : H.Adj z b) =>
    TreeReplacement.unique ht.isAcyclic tw.connected hz hu hb eu eb
  have hnew : P (insert z S) := by
    refine ⟨mem_insert_of_mem hr,isTree_induce_insert_of_unique_adj tw hz hu eu (@uniq),?_⟩
    rw [image_insert]
    apply hp.grow (a := u.val) (mem_image_of_mem _ hu) _ _ eu
    · intro y hy ey
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact congrArg Subtype.val (uniq hb ey)
    · intro h
      obtain ⟨b,hb,he⟩ := mem_image.mp h
      exact hz (Subtype.ext he ▸ hb)
    · exact fun he => hx (he ▸ (show z.val ∈ T from z.2))
  have := hm _ (mem_filter.mpr ⟨mem_univ _,hnew⟩)
  rw [card_insert_of_notMem hz] at this
  omega

theorem half (h : RootPartition G x T) :
    ∃ A : Finset α, A ⊆ T ∧ T.card ≤ 2*A.card ∧
      (G.induce ((insert x A : Finset α) : Set α)).IsTree := by
  obtain ⟨A,B,rfl,hd,ha,hb⟩ := h
  have := card_union_of_disjoint hd
  rcases le_total A.card B.card with h|h
  · exact ⟨B,subset_union_right,by omega,hb⟩
  · exact ⟨A,subset_union_left,by omega,ha⟩

end RootPartition
end WOW199
