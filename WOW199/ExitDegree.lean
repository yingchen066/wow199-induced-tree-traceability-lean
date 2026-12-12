/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.DirectedCount
public import WOW199.ExitOrder

/-!
# Degree bounds on the order of the components

For a possible non-clique component, allow every other contacting
row as a successor. Opening a directed cycle immediately after this
component discards that one provisional arc.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {S : Finset α}

def CutArc (G : SimpleGraph α) (S : Finset α)
    (f : (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≃ ↥S) (x y : ↥S) :=
  x ≠ y ∧ f.symm x ∈ compNbhd G S y.1 ∧
    (G.IsClique (cutPart G S (f.symm x) : Set α) → ExitArc G S f x y)

variable {f : (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≃ ↥S}

theorem cutArc_out (he : HasEntrances G S f)
    (hs : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) (x : ↥S) :
    vertexConnectivity G ≤ (univ.filter (CutArc G S f x)).card + 1 := by
  by_cases hcl : G.IsClique (cutPart G S (f.symm x) : Set α)
  · have hle := clique_exit_count hs hcl (he.contact x)
    apply hle.trans
    apply Nat.add_le_add_right
    let A := univ.filter (CutArc G S f x)
    have hsub : exits G S (f.symm x) x.val ⊆ A.image Subtype.val := by
      intro y hy
      obtain ⟨hys,hy'⟩ := mem_filter.mp hy
      exact mem_image.mpr ⟨⟨y,hys⟩,mem_filter.mpr ⟨mem_univ _,
        fun h => hy'.1 (congrArg Subtype.val h),hy'.contact,fun _ => hy'⟩,rfl⟩
    exact (card_le_card hsub).trans card_image_le
  · have h := tight_column_degree G S hs (f.symm x)
    refine h.trans ((card_le_card ?_).trans (card_insert_le x _))
    intro y hy
    by_cases hxy : x = y
    · exact mem_insert.mpr (.inl hxy.symm)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hxy,(mem_filter.mp hy).2,
      fun h => (hcl h).elim⟩)

omit [Nontrivial α] in
lemma cutArc_in_contact (he : HasEntrances G S f) (y : ↥S) :
    (univ.filter (CutArc G S f · y)).card + 1 ≤ (compNbhd G S y.1).card := by
  let A := univ.filter (CutArc G S f · y)
  have hsub : (insert y A).image f.symm ⊆ compNbhd G S y.1 := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    rcases mem_insert.mp hx with rfl|hx
    · exact (mem_cutNeighbors.mp (he.contact x)).2
    · exact (mem_filter.mp hx).2.2.1
  have hn : y ∉ A := fun h => (mem_filter.mp h).2.1 rfl
  have hh := card_le_card hsub
  rw [card_image_of_injective _ f.symm.injective,card_insert_of_notMem hn] at hh
  exact hh

omit [Nontrivial α] in
theorem cutArc_in (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (he : HasEntrances G S f) (y : ↥S) :
    (univ.filter (CutArc G S f · y)).card ≤ vertexConnectivity G := by
  have := cutArc_in_contact he y
  have := nonClique_component_nbhd_bound G hκ S y.1 y.2
  omega

omit [Nontrivial α] in
theorem cutArc_marked (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (he : HasEntrances G S f)
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (hn : ¬ G.IsClique (cutPart G S c : Set α)) (y : ↥S) (hy : c ∈ compNbhd G S y.1) :
    (univ.filter (CutArc G S f · y)).card + 1 ≤ vertexConnectivity G := by
  let NC := (compNbhd G S y.1).filter fun d =>
    ¬ G.IsClique {v : α | ∃ hv : v ∉ S,
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v,hv⟩ = d}
  have hc : c ∈ NC := mem_filter.mpr ⟨hy,fun h => hn fun _ hu _ hv hne =>
    h (mem_cutPart.mp hu) (mem_cutPart.mp hv) hne⟩
  have h := nonClique_component_nbhd_bound G hκ S y.1 y.2
  change (compNbhd G S y.1).card + NC.card ≤ vertexConnectivity G + 1 at h
  have := cutArc_in_contact he y
  have := card_pos.mpr (show NC.Nonempty from ⟨c,hc⟩)
  omega

omit [Nontrivial α] in
private lemma open_cut_cycle {a : ↥S}
    (hcl : ∀ x : ↥S, x ≠ a → G.IsClique (cutPart G S (f.symm x) : Set α))
    (hc : Directed.CycleOn (CutArc G S f) univ) :
    ∃ L : List ↥S, L.Nodup ∧ L.IsChain (ExitArc G S f) ∧ ∀ x, x ∈ L := by
  obtain ⟨L,hn,hm,hch⟩ := hc.rotate (mem_univ a)
  have ht : (L ++ [a]).IsChain (CutArc G S f) := (List.isChain_cons.mp hch).2
  obtain ⟨hl,hr,hh⟩ := List.isChain_append.mp ht
  have ha := (List.nodup_cons.mp hn).1
  refine ⟨L ++ [a],List.nodup_append_comm.mpr hn,List.isChain_append.mpr
    ⟨hl.imp_of_mem_imp ?_,by simp,?_⟩,?_⟩
  · intro x y hx _ h
    exact h.2.2 (hcl x (fun h => ha (h ▸ hx)))
  · intro x hx y hy
    have hxl : x ∈ L := by
      by_cases hl : L = []
      · simp [hl] at hx
      rw [List.getLast?_eq_some_getLast hl] at hx
      rw [← Option.mem_some_iff.mp hx]
      exact List.getLast_mem hl
    exact (hh x hx y hy).2.2 (hcl x (fun h => ha (h ▸ hxl)))
  · intro x
    have hx : x ∈ (a :: L).toFinset := hm.symm ▸ mem_univ x
    simpa [or_comm] using hx


/-- All components are cliques. The transition graph has a spanning path,
so no provisional arc is needed. -/
theorem traceable_of_clique_entrances
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (he : HasEntrances G S f)
    (hs : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hn : 3*S.card ≤ 4*vertexConnectivity G+1 ∨
      (2*S.card < 3*vertexConnectivity G ∧ ∃ z ∈ S, (compNbhd G S z).card ≤ 2))
    (hcl : ∀ c, G.IsClique (cutPart G S c : Set α)) : HasHamiltonianPath G := by
  have hpos : 0 < S.card := by
    rw [Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_coe] at hs
    omega
  let : Nonempty ↥S := (card_pos.mp hpos).to_subtype
  have hs' : 3*Fintype.card ↥S ≤ 4*vertexConnectivity G+1 ∨
      (2*Fintype.card ↥S < 3*vertexConnectivity G ∧
        ∃ z, (univ.filter (CutArc G S f · z)).card ≤ 1) := by
    rw [Fintype.card_coe]
    rcases hn with h|⟨h,z,hz,hdeg⟩
    · exact .inl h
    exact .inr ⟨h,⟨z,hz⟩,Nat.le_of_succ_le_succ ((cutArc_in_contact he ⟨z,hz⟩).trans hdeg)⟩
  obtain ⟨L,hnd,hch,hcov⟩ := Directed.spanning_path_or_low hk hs'
    (fun x h => h.1 rfl) (cutArc_out he hs) (cutArc_in hκ he)
  exact traceable_of_exit_order he L hnd (hch.imp fun _ _ h => h.2.2 (hcl _)) hcov

/-- A non-clique marks at least k rows. Open the spanning transition
cycle after this component, dispensing with its provisional exit. -/
theorem traceable_of_exceptional_entrances
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (he : HasEntrances G S f)
    (hs : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hn : 2*S.card+2 ≤ 3*vertexConnectivity G)
    {d : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (hd : ¬ G.IsClique (cutPart G S d : Set α))
    (hcl : ∀ c, c ≠ d → G.IsClique (cutPart G S c : Set α)) : HasHamiltonianPath G := by
  let B := univ.filter fun y : ↥S => d ∈ compNbhd G S y.1
  let : Nonempty ↥S := ⟨f d⟩
  have hin : ∀ y, (univ.filter (CutArc G S f · y)).card +
      (if y ∈ B then 1 else 0) ≤ vertexConnectivity G := by
    intro y
    split
    · rename_i hy
      exact cutArc_marked hκ he hd y (mem_filter.mp hy).2
    · exact cutArc_in hκ he y
  have hc := Directed.spanning_cycle (show 2 ≤ vertexConnectivity G by omega)
    (by rw [Fintype.card_coe]; exact hn) (fun x h => h.1 rfl) (cutArc_out he hs) hin
      (tight_column_degree G S hs d)
  obtain ⟨L,hnd,hch,hcov⟩ := open_cut_cycle (a := f d)
    (fun x hx => hcl _ fun h => hx ((f.symm_apply_eq).mp h)) hc
  exact traceable_of_exit_order he L hnd hch hcov

end WOW199
