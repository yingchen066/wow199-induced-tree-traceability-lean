/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.DominatingHops

/-!
# Exchanging a single vertex of a longest cycle

A position whose vertex and both cyclic neighbors are unchanged
retains precisely the same two neighbors.
-/

@[expose] public section
namespace WOW199.DominatingLongest
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C : List α} {x b u : α}

private lemma fixed (hx : x ∉ C) (hu : u ∈ C) (hne : u ≠ b) :
    Equiv.swap x b u = u :=
  Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hu)) hne

private lemma map_cycle (s : DominatingLongest G C) (f : α ≃ α)
    (h : ∀ u ∈ C, G.Adj (f u) (f (cycSucc C u))) :
    DominatingLongest G (C.map f) := by
  refine ⟨⟨by simpa using s.cycle.1,s.cycle.2.1.map f.injective,?_,?_⟩,
    fun L hl => by simpa using s.longest L hl,fun L hl he => s.cover L hl (by simpa using he)⟩
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    rw [List.length_map] at hi
    have hi' : i < C.length := by omega
    have e := h C[i] (List.getElem_mem _)
    simp only [cycSucc_idx s.cycle.2.1 s.pos hi',Nat.mod_eq_of_lt hi] at e
    simpa only [List.getElem_map] using e
  intro hn
  have hp := s.pos
  have hi : C.length - 1 < C.length := by omega
  have e := h C[C.length-1] (List.getElem_mem _)
  simp only [cycSucc_idx s.cycle.2.1 hp hi,Nat.sub_add_cancel hp,Nat.mod_self] at e
  rw [List.getLast_map,List.head_map,List.getLast_eq_getElem,List.head_eq_getElem_zero]
  exact e

theorem exchange (s : DominatingLongest G C) (hx : x ∉ C) (h : CanReplace G C x b) :
    DominatingLongest G (C.map (Equiv.swap x b)) := by
  apply s.map_cycle
  intro u hu
  have e := cycSucc_adj s.cycle hu
  have hm := cycSucc_mem s.pos u
  by_cases he : u = b
  · subst u
    rw [Equiv.swap_apply_right,fixed hx hm e.ne.symm]
    exact h.2.2
  rw [fixed hx hu he]
  by_cases he' : cycSucc C u = b
  · rw [he',Equiv.swap_apply_right]
    have ep := h.2.1
    rw [← he',cycPred_cycSucc s.cycle.2.1 s.pos hu] at ep
    exact ep.symm
  rwa [fixed hx hm he']

lemma missing (hx : x ∉ C) (b : α) : b ∉ C.map (Equiv.swap x b) := by
  intro h
  obtain ⟨v,hv,he⟩ := List.mem_map.mp h
  have : v = x := (Equiv.swap x b).injective (he.trans (Equiv.swap_apply_left x b).symm)
  exact hx (this ▸ hv)

lemma still_missing (hx : x ∉ C) (hw : u ∉ C) (hne : u ≠ x) (b : α) :
    u ∉ C.map (Equiv.swap x b) := by
  intro h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  by_cases he : v = b
  · subst v
    exact hne (Equiv.swap_apply_right x b)
  by_cases he' : v = x
  · exact hx (he' ▸ hv)
  exact hw (by rwa [Equiv.swap_apply_of_ne_of_ne he' he])

lemma unchanged (s : DominatingLongest G C) (hx : x ∉ C) (hu : u ∈ C)
    (hne : u ≠ b) (hl : cycPred C u ≠ b) (hr : cycSucc C u ≠ b) :
    let D := C.map (Equiv.swap x b)
    u ∈ D ∧ cycPred D u = cycPred C u ∧ cycSucc D u = cycSucc C u := by
  intro D
  let f := Equiv.swap x b
  have hh : f u = u := fixed hx hu hne
  have hd : D.Nodup := s.cycle.2.1.map f.injective
  have he : D.length = C.length := List.length_map _
  have hp : 0 < D.length := he.symm ▸ s.pos
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
  have hi' : i < D.length := by omega
  have h0 : D[i] = C[i] := by simpa only [D,List.getElem_map] using hh
  refine ⟨h0 ▸ List.getElem_mem _,?_,?_⟩
  · have h1 := cycPred_idx hd hp hi'
    rw [h0] at h1
    have h2 := fixed hx (cycPred_mem s.pos C[i]) hl
    rw [cycPred_idx s.cycle.2.1 s.pos hi] at h2
    rw [h1,cycPred_idx s.cycle.2.1 s.pos hi]
    simpa only [D,List.getElem_map,List.length_map] using h2
  · have h1 := cycSucc_idx hd hp hi'
    rw [h0] at h1
    have h2 := fixed hx (cycSucc_mem s.pos C[i]) hr
    rw [cycSucc_idx s.cycle.2.1 s.pos hi] at h2
    rw [h1,cycSucc_idx s.cycle.2.1 s.pos hi]
    simpa only [D,List.getElem_map,List.length_map] using h2

end WOW199.DominatingLongest
