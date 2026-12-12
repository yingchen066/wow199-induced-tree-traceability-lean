/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.CycleSplice
public import WOW199.FactorExistence

/-!
# Spanning 2-regular subgraphs with at most two components
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {F G : SimpleGraph α}

omit [DecidableEq α] in
private lemma cycle_support (h2 : ∀ v, Nat.card (F.neighborSet v) = 2)
    (c : F.ConnectedComponent) :
    ∃ (v : α) (p : F.Walk v v), p.IsCycle ∧ ∀ u, u ∈ p.support ↔ F.connectedComponentMk u = c := by
  obtain ⟨v,hv⟩ := Quot.exists_rep c
  have hcy : F.IsCycles := fun v _ => h2 v
  have hnv : (F.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by change Nat.card _ ≠ _; rw [h2]; omega)
  have hvc : v ∈ c.supp := hv
  obtain ⟨p,hp,he⟩ := hcy.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hvc hnv
  exact ⟨v,p,hp,fun u => by rw [← Walk.mem_verts_toSubgraph,he]; rfl⟩

/-- Every component of a 2-factor spans a Hamiltonian part of G. -/
theorem two_factor_component_hamiltonian (hf : F ≤ G)
    (h2 : ∀ v, Nat.card (F.neighborSet v) = 2) (c : F.ConnectedComponent)
    (A : Finset α) (ha : ∀ u, u ∈ A ↔ F.connectedComponentMk u = c) :
    (G.induce (A : Set α)).IsHamiltonian := by
  obtain ⟨v,p,hp,he⟩ := cycle_support h2 c
  have hm (u) : u ∈ p.support ↔ u ∈ A := (he u).trans (ha u).symm
  let q := p.induce (A : Set α) fun u hu => (hm u).mp hu
  have hq : q.IsHamiltonianCycle := by
    apply Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    refine ⟨Walk.isCycle_induce.mpr hp,fun u => ?_⟩
    rw [show q = _ from rfl,Walk.support_induce]
    exact (List.mem_attachWith _ _).mpr ((hm u.1).mpr u.2)
  exact hq.isHamiltonian.mono (fun _ _ h => hf h)

/-- The number of components refers to the spanning subgraph F. -/
theorem traceable_of_two_factor_le_two [Nontrivial α] (hconn : G.Connected)
    (hf : F ≤ G) (h2 : ∀ v, Nat.card (F.neighborSet v) = 2)
    (hle : Nat.card F.ConnectedComponent ≤ 2) : HasHamiltonianPath G := by
  classical
  let : Fintype F.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hle
  let c := F.connectedComponentMk (Classical.arbitrary α)
  by_cases h : ∀ v, F.connectedComponentMk v = c
  · obtain ⟨v,p,hp,he⟩ := cycle_support h2 c
    have hp' : p.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
        ⟨hp,fun u => (he u).mpr (h u)⟩
    exact ⟨_,_,_,hp'.isHamiltonian_dropLast.mapLe hf⟩
  push Not at h
  obtain ⟨v,hv⟩ := h
  let d := F.connectedComponentMk v
  have hcd : c ≠ d := Ne.symm hv
  have hall : ({c,d} : Finset F.ConnectedComponent) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,card_pair hcd]; exact hle)
  let D := fun e => univ.filter fun u => F.connectedComponentMk u = e
  have hm (e u) : u ∈ D e ↔ F.connectedComponentMk u = e := by simp [D]
  apply traceable_of_two_hamiltonian_parts G hconn (D c) (D d) _ _
    (two_factor_component_hamiltonian hf h2 c _ (hm c))
    (two_factor_component_hamiltonian hf h2 d _ (hm d))
  · exact disjoint_left.mpr fun u hu hv' => hcd (((hm c u).mp hu).symm.trans ((hm d u).mp hv'))
  · apply eq_univ_of_forall
    intro u
    rw [mem_union,hm,hm]
    have hu : F.connectedComponentMk u ∈ ({c,d} : Finset F.ConnectedComponent) :=
      hall.symm ▸ mem_univ _
    simpa using hu

end WOW199
