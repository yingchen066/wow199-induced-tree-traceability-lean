/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ApexSize
public import WOW199.AlphaK3Main
public import WOW199.Expansion
public import WOW199.GeneralOrder2k6

/-!
# Traceability when deleting one vertex leaves a bipartite graph

In the equal-side case, first complete the columns missing the deleted
vertex by bipartite degree-sum closure. A row which still has degree
only k-1 at the boundary would contradict the apex overlap bound.
-/

@[expose] public section
namespace WOW199.Apex
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]
  {G : SimpleGraph α} {k : ℕ} {z : α} {A B : Finset α}

private lemma filled_row (s : Sides G k z A B) (hk : 6 ≤ k)
    (hb : B.card ≤ 2*k-2) (x : ↥A) :
    B.card + 1 ≤ (univ.filter (fun y : ↥B => G.Adj x.val y.val ∨ ¬G.Adj z y.val)).card +
      (k-1) := by
  let F := B.filter (fun y => G.Adj x.val y ∨ ¬G.Adj z y)
  have he : (univ.filter (fun y : ↥B => G.Adj x.val y.val ∨ ¬G.Adj z y.val)).card =
      F.card := by
    exact card_bij (fun y _ => y.val)
      (fun y hy => mem_filter.mpr ⟨y.2,(mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun u hu => ⟨⟨u,(mem_filter.mp hu).1⟩,mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp hu).2⟩,rfl⟩)
  rw [he]
  have hsub : N G B x.val ⊆ F := fun y h => mem_filter.mpr
    ⟨(mem_N.mp h).1,Or.inl (mem_N.mp h).2⟩
  have hlow := s.low x.2
  have hle := card_le_card hsub
  by_contra! hf
  have hd : (N G B x.val).card = k-1 := by omega
  have hx : G.Adj z x.val := by
    have := s.lower x.2
    split at this <;> first | assumption | omega
  have heq := eq_of_subset_of_card_le hsub (by omega)
  have hcov : B ⊆ N G B z ∪ N G B x.val := by
    intro y hy
    by_cases h : G.Adj z y
    · exact mem_union_left _ (mem_N.mpr ⟨hy,h⟩)
    · rw [heq]
      exact mem_union_right _ (mem_filter.mpr ⟨hy,Or.inr h⟩)
  have := s.overlap x.2 hx hd
  have := card_union_add_card_inter (N G B z) (N G B x.val)
  have := card_le_card hcov
  have := s.upper z
  omega

theorem Sides.cycle (s : Sides G k z A B) (hk : 6 ≤ k)
    (hab : A.card = B.card) (hm : 2 ≤ B.card) (hb : B.card ≤ 2*k-2) :
    HasBipHamCycle B.card (X := ↥A) (Y := ↥B) (fun x y => G.Adj x.val y.val) := by
  let R := fun (x : ↥A) (y : ↥B) => G.Adj x.val y.val ∨ ¬G.Adj z y.val
  apply go26_bip_closure_monotone hm (B' := R) (fun _ _ h => Or.inl h)
  · intro x y h hn
    have hz : ¬G.Adj z y.val := h.resolve_left hn
    rw [go26_sub_degX_eq,go26_sub_degY_eq]
    change B.card + 1 ≤ (N G B x.val).card + (N G A y.val).card
    have := s.low x.2
    have hcol := s.flip.lower y.2
    simp only [hz,ite_false] at hcol
    omega
  apply bipartite_chvatal_hamiltonian hm (by simpa using hab) (by simp) R
  rintro r q hr hq hrq ⟨hr',hq'⟩
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.sub_pos_of_lt hq).trans_le hr')
  obtain ⟨y,hy⟩ := card_pos.mp ((Nat.sub_pos_of_lt hr).trans_le hq')
  have hl : k-1 ≤ (univ.filter (fun x => R x y)).card := by
    have hsub : (univ.filter (fun x : ↥A => G.Adj x.val y.val)) ⊆
        (univ.filter (fun x => R x y)) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hx).2⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [go26_sub_degY_eq]
    exact s.flip.low y.2
  have hu : B.card + 1 ≤ (univ.filter (fun y => R x y)).card + (k-1) := filled_row s hk hb x
  have hxr : (univ.filter (fun y => R x y)).card ≤ r := by
    convert (mem_filter.mp hx).2 using 1
    congr 2
  have hyq : (univ.filter (fun x => R x y)).card ≤ q := by
    convert (mem_filter.mp hy).2 using 1
    congr 2
  omega

variable [Nontrivial α]

private lemma start (s : Sides G k z A B) (hk : 6 ≤ k)
    (hab : A.card = B.card) (hm : 2 ≤ B.card) (hb : B.card ≤ 2*k-2)
    {y : α} (hy : y ∈ A) (hadj : G.Adj z y) : HasHamiltonianPath G := by
  have hsub : insert z A \ {z} = A := by
    ext x
    by_cases h : x = z
    · simp [h,s.left]
    · simp [h]
  refine go26_hamPath_of_prefix_and_bipHamCycle (G := G) (S := insert z A)
    (I := B) (S₀ := {z}) (I₀ := ∅) (P₀ := [z]) (y := y)
    (disjoint_insert_left.mpr ⟨s.right,s.disj⟩) (by rw [insert_union,s.parts])
    (by simp) (empty_subset _) (by simp) (by simp) (by simp) (by simp)
    (show 1 ≤ B.card by omega) ?_ (by rwa [hsub]) hadj
  rw [hsub,sdiff_empty]
  exact s.cycle hk hab hm hb

private lemma ordered (s : Sides G (vertexConnectivity G) z A B)
    (hconn : G.Connected) (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hab : A.card ≤ B.card) : HasHamiltonianPath G := by
  by_cases hn : Fintype.card α ≤ 2 * vertexConnectivity G + 8
  · exact wow199_traceable_of_card_le_two_kappa_add_eight G hconn hκ hn
  have ho : Fintype.card α = A.card+B.card+1 := by
    rw [← card_univ,← s.parts,card_insert_of_notMem (by simp [s.left,s.right]),
      card_union_of_disjoint s.disj]
  by_cases hb : B.card ≤ A.card + 1
  · have hbound := s.size_bound hab hb (by omega)
    by_cases he : A.card = B.card
    · obtain ⟨y,hy⟩ := hconn.preconnected.exists_adj_of_nontrivial z
      have hmem : y ∈ insert z (A ∪ B) := by rw [s.parts]; exact mem_univ _
      rcases mem_union.mp ((mem_insert.mp hmem).resolve_left hy.ne') with h | h
      · exact start s (by omega) he (by omega) hbound h hy
      · exact start s.flip (by omega) he.symm (by omega) (by omega) h hy
    · exact wow199_traceable_of_balanced_indep_extended G hconn hκ B s.col (by omega) (by omega)
  · exact wow199_traceable_of_majority_independent G hconn hκ B s.col (by omega)

theorem Sides.traceable (s : Sides G (vertexConnectivity G) z A B)
    (hconn : G.Connected) (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    HasHamiltonianPath G := by
  rcases le_total A.card B.card with h | h
  · exact ordered s hconn hκ h
  · exact ordered s.flip hconn hκ h

end WOW199.Apex
