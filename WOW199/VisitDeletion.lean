/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.LocalDeletions

/-!
# Deleting a simplicial vertex while retaining the double visits
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

namespace HasDoubleVisits
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

theorem walks (h : HasDoubleVisits G) : HasSpanningWalks G := by
  intro x hx
  obtain ⟨L,hL,hc⟩ := h x hx
  exact ⟨L,hL,fun v => List.count_pos_iff.mp (by rw [hc]; split <;> decide),
    fun v hv => (hc v).trans (ite_eq_right (Ne.symm hv))⟩

/-- A vertex which is nonsimplicial after deletion was already
nonsimplicial before deletion. Bypass the removed vertex in its walk.
If both neighbors coincide, suppressing the stay gives a spanning path. -/
theorem delete (h : HasDoubleVisits G) {x : α} (hx : G.IsClique {v | G.Adj x v})
    (hn : ¬HasHamiltonianPath (G.induce ({x}ᶜ : Set α))) :
    HasDoubleVisits (G.induce ({x}ᶜ : Set α)) := by
  intro z hz
  have hz' : ¬G.IsClique {v | G.Adj z.val v} :=
    fun hh => hz (fun _ ha _ hb ne => hh ha hb (fun e => ne (Subtype.ext e)))
  obtain ⟨L,hl,hc⟩ := h z.val hz'
  have he : L.count x = 1 := (hc x).trans (ite_eq_right z.2)
  obtain ⟨A,B,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0 < L.count x))
  have hc' : (A ++ B).IsChain (fun a b => a = b ∨ G.Adj a b) := by
    refine List.isChain_append.mpr ⟨hl.left_of_append.imp (fun _ _ e => .inr e),
      hl.right_of_append.of_cons.imp (fun _ _ e => .inr e),?_⟩
    intro a ha b hb
    have e := (List.isChain_append.mp hl).2.2 a ha x (by simp)
    have f := (List.isChain_cons.mp hl.right_of_append).1 b hb
    exact or_iff_not_imp_left.mpr (hx e.symm f)
  have hall (v) (hv : v ∈ A ++ B) : v ∈ ({x}ᶜ : Set α) := by
    intro hvx
    have : v = x := hvx
    subst v
    have := List.count_pos_iff.mpr hv
    rw [List.count_append,List.count_cons_self] at he
    rw [List.count_append] at this
    omega
  let P := (A ++ B).attachWith (· ∈ ({x}ᶜ : Set α)) hall
  let : BEq ↥({x}ᶜ : Set α) := instBEqOfDecidableEq
  have cnt (v : ↥({x}ᶜ : Set α)) : P.count v = if z = v then 2 else 1 := by
    have hv := hc v.val
    have hvx : x ≠ v.val := Ne.symm v.2
    rw [List.count_append,List.count_cons_of_ne hvx] at hv
    have hp : P.map Subtype.val = A ++ B := List.attachWith_map_subtype_val _
    rw [← List.count_map_of_injective P Subtype.val Subtype.val_injective v,hp,List.count_append,hv]
    simp only [Subtype.val_inj]
  refine VisitWeights.strict_double z hn ?_ ?_ cnt
  · have he : P.map Subtype.val = A ++ B := List.attachWith_map_subtype_val _
    rw [← he,List.isChain_map] at hc'
    exact hc'.imp fun _ _ e => e.imp_left Subtype.ext
  · exact fun v => List.count_pos_iff.mp (by rw [cnt]; split <;> decide)

end HasDoubleVisits
end WOW199
