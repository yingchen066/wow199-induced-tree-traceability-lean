/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.DuoOrder
public import WOW199.EndpointExterior

/-!
# Confined endpoints and forbidden chords of an optimal two-path cover
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {P Q : List α}

namespace OptimalDuo

lemma reorder (s : OptimalDuo G P Q) {R : List α} (hr : R.IsChain G.Adj) (hp : R.Perm P) :
    OptimalDuo G R Q :=
  ⟨⟨hr,s.second,fun v => by rw [hp.count_eq,s.cover]⟩,s.short⟩

lemma confined (s : OptimalDuo G P Q) {u v : α}
    (hu : CycleSplice.starts G P.toFinset u) (e : G.Adj u v) : v ∈ P.toFinset := by
  by_contra hv
  obtain ⟨R,hr,hn,hc,hm,rfl⟩ := hu
  have hp : R.Perm P := List.perm_iff_count.mpr fun y => by
    simp only [hn.count,s.simple.count,hm,List.mem_toFinset]
  obtain ⟨A,B,rfl⟩ := List.append_of_mem ((s.mem v).resolve_left
    (fun h => hv (List.mem_toFinset.mpr h)))
  have h : PathDuo G (R.reverse ++ v :: B) A := by
    refine ⟨?_,s.second.left_of_append,fun y => ?_⟩
    · apply MinimumCut.append_chain (List.isChain_reverse.mpr
        (hc.imp fun _ _ e => e.symm)) s.second.right_of_append
      intro _ _
      rw [List.getLast_reverse]
      exact e
    · have h := s.cover y
      rw [List.count_append] at h
      rw [List.count_append,List.count_reverse,hp.count_eq]
      omega
  have := s.short _ _ h
  simp at this

/-- An endpoint of Q meets position i. No edge from the initial
point of P can hit any of the next |Q| positions, or rotating P
would violate the margin at the beginning of the rotated path. -/
theorem chord_gap (s : OptimalDuo G P Q) (hp : P ≠ [])
    {u : α} (hu : CycleSplice.starts G Q.toFinset u)
    (i j : ℕ) (hi : i < P.length) (hj : j < P.length) (hij : i < j)
    (ha : G.Adj u P[i]) (hb : G.Adj (P.head hp) P[j]) :
    i + Q.length < j := by
  let A := P.take j
  let B := P.drop j
  have hn : A.length = j := List.length_take_of_le hj.le
  have h : (A.reverse ++ B).IsChain G.Adj := by
    apply MinimumCut.append_chain (List.isChain_reverse.mpr
      ((s.first.take _).imp fun _ _ e => e.symm)) (s.first.drop _)
    intro _ _
    rw [List.getLast_reverse,List.head_take,List.head_drop]
    exact hb
  have he : (A.reverse ++ B).Perm P :=
    ((List.reverse_perm A).append_right B).trans (by rw [show A ++ B = P from List.take_append_drop _ _])
  have hl : j-1-i < A.reverse.length := by rw [List.length_reverse,hn]; omega
  have hl' : j-1-i < (A.reverse ++ B).length := by rw [List.length_append]; omega
  have ht : (A.reverse ++ B)[j-1-i] = P[i] := by
    rw [List.getElem_append_left hl,List.getElem_reverse,List.getElem_take]
    congr 1
    change (P.take j).length - 1 - (j-1-i) = i
    change (P.take j).length = j at hn
    omega
  have := (s.reorder h he).margins_of_starts hu _ hl' (by rw [ht]; exact ha)
  omega

variable [Fintype α] [Nontrivial α]

theorem long (s : OptimalDuo G P Q) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (hn : ¬HasHamiltonianPath G) :
    pathOrderBound (vertexConnectivity G) ≤ P.length := by
  let E := P.toFinset.filter (CycleSplice.starts G P.toFinset)
  have he (u) : u ∈ E ↔ CycleSplice.starts G P.toFinset u :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨CycleSplice.mem h,h⟩⟩
  have hp := s.swap.nonempty hn
  have hq := s.nonempty hn
  have hne : E.Nonempty :=
    ⟨_,(he _).mpr ⟨P,hp,s.simple,s.first,fun v => List.mem_toFinset.symm,rfl⟩⟩
  have hh : Q.head hq ∉ P.toFinset :=
    disjoint_left.mp s.disjoint.symm (List.mem_toFinset.mpr (List.head_mem hq))
  rw [← List.toFinset_card_of_nodup s.simple]
  exact Rotation.confined_length hc ht hk hn he hne ⟨_,hh⟩
    (fun u hu _ e => s.confined ((he u).mp hu) e)

end OptimalDuo
end WOW199
