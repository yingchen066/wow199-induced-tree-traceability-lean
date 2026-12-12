/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ExitPaths
public import WOW199.MinimumCut

/-!
# Ordering the entrances

Once an entrance bijection is fixed, an arc from x to y means that
the component assigned to x admits a spanning path between the contacts
with x and y. A spanning directed path expands to a Hamiltonian path.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {S : Finset α}

def ExitArc (G : SimpleGraph α) (S : Finset α)
    (f : (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≃ ↥S) (x y : ↥S) :=
  CanExit G S (f.symm x) x.1 y.1

variable {f : (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≃ ↥S}

omit [Nontrivial α] in
lemma HasEntrances.contact (he : HasEntrances G S f) (x : ↥S) :
    x.val ∈ cutNeighbors G S (f.symm x) := by
  obtain ⟨P,hp,_,_,hm,ha⟩ := he (f.symm x)
  rw [Equiv.apply_symm_apply] at ha
  obtain ⟨hv,hc⟩ := mem_cutPart.mp ((hm _).mp (List.head_mem hp))
  exact mem_cutNeighbors.mpr ⟨x.2,mem_compNbhd.mpr ⟨⟨_,hv⟩,hc,ha⟩⟩

omit [Nontrivial α] in
private lemma exit_block (he : HasEntrances G S f) {x : ↥S} {L : List ↥S}
    (hc : (x :: L).IsChain (ExitArc G S f)) :
    ∃ (P : List α) (hp : P ≠ []), P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ v, v ∈ P ↔ v ∈ cutPart G S (f.symm x)) ∧ G.Adj x.val (P.head hp) ∧
      ∀ y : ↥S, L.head? = some y → G.Adj (P.getLast hp) y.1 := by
  cases L with
  | nil =>
    obtain ⟨P,hp,hnd,hch,hm,ha⟩ := he (f.symm x)
    rw [Equiv.apply_symm_apply] at ha
    exact ⟨P,hp,hnd,hch,hm,ha,by simp⟩
  | cons y L =>
    have hh : CanExit G S (f.symm x) x.1 y.1 := (List.isChain_cons_cons.mp hc).1
    obtain ⟨_,P,hp,hnd,hch,hm,ha,hb⟩ := hh
    exact ⟨P,hp,hnd,hch,hm,ha,by simpa using hb⟩

omit [Nontrivial α] in
private lemma expand_exit_chain (he : HasEntrances G S f)
    (L : List ↥S) (hn : L.Nodup) (hc : L.IsChain (ExitArc G S f)) :
    ∃ B : List α, B.Nodup ∧ B.IsChain G.Adj ∧
      (∀ v, v ∈ B ↔ ∃ x ∈ L, v = x.1 ∨ v ∈ cutPart G S (f.symm x)) ∧
      ∀ x : ↥S, L.head? = some x → B.head? = some x.1 := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons x L ih =>
    obtain ⟨hx,hnd⟩ := List.nodup_cons.mp hn
    obtain ⟨B,hbn,hbc,hbm,hbh⟩ := ih hnd (List.isChain_cons.mp hc).2
    obtain ⟨P,hp,hpn,hpc,hpm,ha,hb⟩ := exit_block he hc
    refine ⟨x.1 :: (P ++ B), ?_, ?_, ?_, by simp⟩
    · refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨hpn,hbn,?_⟩⟩
      · intro h
        rcases List.mem_append.mp h with hv|hv
        · exact (mem_cutPart.mp ((hpm _).mp hv)).choose x.2
        obtain ⟨y,hy,hy'|hy'⟩ := (hbm _).mp hv
        · exact hx ((Subtype.ext hy' : x = y).symm ▸ hy)
        · exact (mem_cutPart.mp hy').choose x.2
      · intro u hu v hv huv
        subst v
        obtain ⟨hu',huc⟩ := mem_cutPart.mp ((hpm _).mp hu)
        obtain ⟨y,hy,hy'|hy'⟩ := (hbm _).mp hv
        · exact hu' (hy'.symm ▸ y.2)
        obtain ⟨_,hyc⟩ := mem_cutPart.mp hy'
        exact hx ((f.symm.injective (hyc.symm.trans huc)) ▸ hy)
    · have hch : (x.val :: P).IsChain G.Adj := by
        apply List.isChain_cons.mpr
        exact ⟨by simpa [List.head?_eq_some_head hp] using ha,hpc⟩
      change ((x.1 :: P) ++ B).IsChain G.Adj
      apply MinimumCut.append_chain hch hbc
      intro h₁ h₂
      by_cases hl : L = []
      · exact False.elim (by simpa [hl] using (hbm _).mp (List.head_mem h₂))
      have hhead := hbh _ (List.head?_eq_some_head hl)
      rw [List.head?_eq_some_head h₂] at hhead
      rw [Option.some.inj hhead,List.getLast_cons hp]
      exact hb _ (List.head?_eq_some_head hl)
    · intro v
      simp only [List.mem_cons,List.mem_append,hpm,hbm]
      constructor
      · rintro (h|h|⟨y,hy,hy'⟩)
        · exact ⟨x,.inl rfl,.inl h⟩
        · exact ⟨x,.inl rfl,.inr h⟩
        · exact ⟨y,.inr hy,hy'⟩
      · rintro ⟨y,rfl|hy,h⟩
        · exact h.imp_right Or.inl
        · exact .inr (.inr ⟨y,hy,h⟩)

/-- A spanning ordering of the cut by feasible transitions suffices. -/
theorem traceable_of_exit_order (he : HasEntrances G S f)
    (L : List ↥S) (hn : L.Nodup) (hc : L.IsChain (ExitArc G S f))
    (hcov : ∀ x : ↥S, x ∈ L) : HasHamiltonianPath G := by
  obtain ⟨B,hbn,hbc,hbm,_⟩ := expand_exit_chain he L hn hc
  apply hasHamiltonianPath_of_chain B hbn hbc
  intro v
  apply (hbm _).mpr
  by_cases hv : v ∈ S
  · exact ⟨⟨v,hv⟩,hcov _,.inl rfl⟩
  let c := (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v,hv⟩
  exact ⟨f c,hcov _,.inr (mem_cutPart.mpr ⟨hv,(f.symm_apply_apply c).symm⟩)⟩

end WOW199
