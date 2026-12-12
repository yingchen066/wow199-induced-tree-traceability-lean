/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.BullContraction

/-!
# Connectivity after contracting an edge

A separator in the contraction lifts to one of the same size unless
it contains the merged vertex. In the latter case the lift contains
both ends of the edge and has one more vertex.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {x y : α}

namespace Contract

private lemma project (hc : G.Connected) (f : α → β) (hs : Function.Surjective f)
    (he : ∀ a b, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b)) : H.Connected := by
  let : Nonempty β := hc.nonempty.map f
  have aux : ∀ {a b}, G.Walk a b → H.Reachable (f a) (f b) := by
    intro a b p
    induction p with
    | nil => exact .refl _
    | @cons a b c e p ih =>
      rcases he _ _ e with e|e
      · rw [e]; exact ih
      · exact e.reachable.trans ih
  refine ⟨fun u v => ?_⟩
  obtain ⟨a,rfl⟩ := hs u
  obtain ⟨b,rfl⟩ := hs v
  obtain ⟨p⟩ := hc a b
  exact aux p

variable [DecidableEq α]

def merge (hne : x ≠ y) (a : α) : ↥({y}ᶜ : Set α) :=
  if h : a = y then ⟨x,hne⟩ else ⟨a,h⟩

lemma merge_val (hne : x ≠ y) (a : ↥({y}ᶜ : Set α)) : merge hne a.1 = a := by
  have h : a.1 ≠ y := a.2
  simp [merge,h]

lemma merge_edge (hne : x ≠ y) {a b : α} (e : G.Adj a b) :
    merge hne a = merge hne b ∨ (contractEdge G x y).Adj (merge hne a) (merge hne b) := by
  apply or_iff_not_imp_left.mpr
  intro h
  refine ⟨h,?_⟩
  unfold merge
  split <;> split <;> subst_vars
  · exact (e.ne rfl).elim
  · exact .inr (.inl ⟨rfl,e⟩)
  · exact .inr (.inr ⟨rfl,e.symm⟩)
  · exact .inl e

lemma project_compl (hne : x ≠ y) {S : Finset ↥({y}ᶜ : Set α)} {R : Finset α}
    (hp : ∀ a, a ∈ R ↔ merge hne a ∈ S)
    (hc : (G.induce ((R : Set α)ᶜ)).Connected) :
    ((contractEdge G x y).induce ((S : Set _)ᶜ)).Connected := by
  let f : ↥((R : Set α)ᶜ) → ↥((S : Set _)ᶜ) :=
    fun a => ⟨merge hne a.val,fun h => a.2 ((hp _).mpr h)⟩
  apply project hc f
  · intro b
    have h : b.val.val ∉ R := fun h => b.2 (by
      have := (hp _).mp h
      rwa [merge_val] at this)
    exact ⟨⟨_,h⟩,Subtype.ext (merge_val hne b.val)⟩
  · intro a b e
    exact (merge_edge hne (show G.Adj a.1 b.1 from e)).imp_left (fun he => Subtype.ext he)

lemma image_mem {S : Finset ↥({y}ᶜ : Set α)} (hne : x ≠ y) {a : α} (ha : a ≠ y) :
    a ∈ S.image Subtype.val ↔ merge hne a ∈ S := by
  constructor
  · intro h
    obtain ⟨a,hm,rfl⟩ := mem_image.mp h
    rwa [merge_val]
  · intro h
    exact mem_image.mpr ⟨_,h,by simp [merge,ha]⟩

variable [Fintype α]

lemma delete_card (y : α) :
    Fintype.card ↥({y}ᶜ : Set α) = Fintype.card α - 1 := by
  rw [Fintype.card_of_subtype (univ.erase y) (fun z => by simp),
    card_erase_of_mem (mem_univ y),card_univ]

end Contract

variable [Fintype α] [DecidableEq α]

/-- Some minimum vertex separator contains both vertices. -/
def CommonMinCut (G : SimpleGraph α) (x y : α) : Prop :=
  ∃ S : Finset α, S.card = vertexConnectivity G ∧ x ∈ S ∧ y ∈ S ∧
    ¬(G.induce ((S : Set α)ᶜ)).Connected

theorem vertexConnectivity_contractEdge (hne : x ≠ y)
    (hsize : vertexConnectivity G + 2 ≤ Fintype.card α) (hlarge : 3 ≤ Fintype.card α)
    (h : ¬ CommonMinCut G x y) :
    vertexConnectivity G ≤ vertexConnectivity (contractEdge G x y) := by
  have hc := Contract.delete_card y
  let : Nontrivial ↥({y}ᶜ : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply card_le_vertexConnectivity_of_forall_connected (by omega)
  intro S hs
  let R := S.image Subtype.val
  have hr : R.card = S.card := card_image_of_injective _ Subtype.val_injective
  have hy : y ∉ R := by
    intro h
    obtain ⟨a,_,ha⟩ := mem_image.mp h
    exact a.2 ha
  by_cases hx : x ∈ R
  · have ht : (insert y R).card ≤ vertexConnectivity G := by rw [card_insert_of_notMem hy]; omega
    have hg : (G.induce ((insert y R : Finset α) : Set α)ᶜ).Connected := by
      rcases ht.eq_or_lt with he|hl
      · exact by_contra fun hn => h ⟨_,he,mem_insert_of_mem hx,mem_insert_self _ _,hn⟩
      · exact connected_induce_compl_of_card_lt_vertexConnectivity hl
    apply Contract.project_compl hne _ hg
    intro a
    by_cases ha : a = y
    · subst a
      have hm := (Contract.image_mem (S := S) hne hne).mp hx
      simpa [Contract.merge,hne] using hm
    · rw [mem_insert,or_iff_right ha]
      exact Contract.image_mem hne ha
  · have hg : (G.induce ((R : Set α)ᶜ)).Connected :=
      connected_induce_compl_of_card_lt_vertexConnectivity (hr.trans_lt hs)
    apply Contract.project_compl hne _ hg
    intro a
    by_cases ha : a = y
    · subst a
      have hm := mt (Contract.image_mem (S := S) hne hne).mpr hx
      simpa [hy,Contract.merge,hne] using hm
    · exact Contract.image_mem hne ha

end WOW199
