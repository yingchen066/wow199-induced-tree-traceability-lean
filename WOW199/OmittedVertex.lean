/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.DeletionCut
public import WOW199.DuoEndpoints

/-!
# A path omitting a single vertex

On any such path in a nontraceable graph, every neighbor of the
omitted vertex is internal and flanked by two nonneighbors.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {x y : α}

theorem TraceableWithout.optimal (hx : TraceableWithout G x) (hn : ¬HasHamiltonianPath G) :
    ∃ P, OptimalDuo G P [x] := by
  obtain ⟨P,hp,hc,hm⟩ := hx
  let : Nonempty α := ⟨x⟩
  refine ⟨P,⟨hc,List.IsChain.singleton _,fun v => ?_⟩,
    fun _ _ h => List.length_pos_of_ne_nil (h.nonempty hn)⟩
  rw [hp.count]
  by_cases h : v = x
  · subst v; simp [hm]
  · simp [h,Ne.symm h,hm]

theorem OptimalDuo.flanked {P : List α} (s : OptimalDuo G P [x])
    (i : ℕ) (hi : i < P.length) (e : G.Adj x P[i]) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ G.Adj P[i] a ∧ G.Adj P[i] b ∧ ¬G.Adj x a ∧ ¬G.Adj x b := by
  have hm := s.margin (by simp) i hi e
  simp only [List.length_singleton] at hm
  have hl : i-1 < P.length := by omega
  have hr : i+1 < P.length := by omega
  refine ⟨P[i-1],List.getElem_mem _,P[i+1],List.getElem_mem _,fun h => ?_,?_,List.isChain_iff_getElem.mp s.first i hr,
    fun h => ?_,fun h => ?_⟩
  · have := s.simple.getElem_inj_iff.mp h
    omega
  · have h := List.isChain_iff_getElem.mp s.first (i-1) (by omega)
    simpa only [Nat.sub_add_cancel hm.1] using h.symm
  · have := s.gap (by simp) (i-1) i hl hi (by omega) h e
    simp only [List.length_singleton] at this
    omega
  · have := s.gap (by simp) i (i+1) hi hr (by omega) e h
    simp at this

/-- In particular a vertex dominating an adjacent vertex cannot
be omitted by a spanning path of the rest. -/
theorem TraceableWithout.private_neighbors (hx : TraceableWithout G x)
    (hn : ¬HasHamiltonianPath G) (e : G.Adj x y) :
    ∃ a b, a ≠ b ∧ G.Adj y a ∧ G.Adj y b ∧ ¬G.Adj x a ∧ ¬G.Adj x b ∧
      a ≠ x ∧ b ≠ x := by
  obtain ⟨P,s⟩ := hx.optimal hn
  have hnot (y) (hy : y ∈ P) : y ≠ x := fun he =>
    disjoint_left.mp s.disjoint (List.mem_toFinset.mpr hy) (by simp [he])
  have hy := (s.mem y).resolve_right fun h => e.ne (List.mem_singleton.mp h).symm
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨a,ha,b,hb,h⟩ := s.flanked i hi e
  exact ⟨a,b,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,hnot _ ha,hnot _ hb⟩

end WOW199
