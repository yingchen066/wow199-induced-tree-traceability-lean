/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.PathExchange

/-!
# An independent set closed under replacements on a longest path
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {P : List α}

/-- I contains every omitted vertex. At a position where a member
of I sees both flanks, the original vertex belongs to I as well.
At either end only the single existing flank is required. -/
structure ClosedSlots (G : SimpleGraph α) (P : List α) (I : Finset α) : Prop where
  independent : G.IsIndepSet (I : Set α)
  exterior : ∀ x, x ∉ P → x ∈ I
  fill : ∀ x ∈ I, ∀ i (hi : i < P.length),
    (∀ h : 0 < i, G.Adj x P[i-1]) → (∀ h : i+1 < P.length, G.Adj x P[i+1]) → P[i] ∈ I
  margin : ∀ x ∈ I, ∀ i (hi : i < P.length), G.Adj x P[i] → 0 < i ∧ i+1 < P.length
  apart : ∀ x ∈ I, ∀ i (hi : i+1 < P.length), G.Adj x P[i] → ¬G.Adj x P[i+1]

namespace DominatingLongest

variable {C : List α} {a b x u : α} {n : ℕ}

theorem Route.append (r : Route G C n x a) (e : CanReplace G C a b) :
    Route G C (n+1) x b := by
  induction r with
  | nil => exact .cons e (.nil _)
  | cons h _ ih => exact .cons h (ih e)

variable [Fintype α]

theorem Reached.separated (s : DominatingLongest G C) (hx : x ∉ C)
    (h : Reached G C x a) (e : G.Adj a u) : ¬G.Adj a (cycSucc C u) := by
  obtain ⟨k,h⟩ := h
  exact fun f => (s.levels hx (k+1)).2 _ (mem_hopX_succ.mpr ⟨a,h,e⟩)
    (mem_hopX_succ.mpr ⟨a,h,f⟩)

end DominatingLongest

namespace LongestChain
open DominatingLongest

private lemma neighbors (s : DominatingLongest (joinK1 G) (none :: P.map some))
    (i) (hi : i < P.length) :
    let C := none :: P.map some
    cycPred C (some P[i]) = C[i]'(by simp [C]; omega) ∧
    cycSucc C (some P[i]) = C[(i+2) % C.length]'(Nat.mod_lt _ s.pos) := by
  intro C
  have hi' : i+1 < C.length := by simp [C,hi]
  have hi0 : i < C.length := by omega
  have he : C[i+1] = some P[i] := by simp [C]
  have hp := cycSucc_idx s.cycle.2.1 s.pos hi0
  have hm : cycSucc C C[i] = some P[i] := by
    rw [hp]
    change C[(i+1) % C.length]'(Nat.mod_lt _ s.pos) = some P[i]
    simpa only [Nat.mod_eq_of_lt hi'] using he
  constructor
  · rw [← hm,cycPred_cycSucc s.cycle.2.1 s.pos (List.getElem_mem _)]
  · have h := cycSucc_idx s.cycle.2.1 s.pos hi'
    rwa [he] at h

private lemma slot (s : DominatingLongest (joinK1 G) (none :: P.map some))
    {x : α} (i) (hi : i < P.length)
    (hl : ∀ h : 0 < i, G.Adj x P[i-1]) (hr : ∀ h : i+1 < P.length, G.Adj x P[i+1]) :
    CanReplace (joinK1 G) (none :: P.map some) (some x) (some P[i]) := by
  let C := none :: P.map some
  obtain ⟨hp,hs⟩ := neighbors s i hi
  refine ⟨by simp,?_,?_⟩
  · rw [hp]
    cases i with
    | zero => exact trivial
    | succ j =>
      rw [List.getElem_cons_succ,List.getElem_map]
      exact hl (by omega)
  · rw [hs]
    by_cases h : i+1 < P.length
    · have h1 : i+2 < C.length := by simp [C]; omega
      change (joinK1 G).Adj (some x) (C[(i+2) % C.length]'(Nat.mod_lt _ s.pos))
      simp only [Nat.mod_eq_of_lt h1]
      simp only [C,List.getElem_cons_succ,List.getElem_map]
      exact hr h
    · have h1 : i+2 = C.length := by simp [C]; omega
      have h0 : (i+2) % C.length = 0 := by rw [h1,Nat.mod_self]
      change (joinK1 G).Adj (some x) (C[(i+2) % C.length]'(Nat.mod_lt _ s.pos))
      simp only [h0]
      exact trivial

variable [Fintype α]

theorem slots_of_augment (s : DominatingLongest (joinK1 G) (none :: P.map some)) :
    ∃ I, ClosedSlots G P I := by
  let H := joinK1 G
  let C := none :: P.map some
  let I := univ.filter (fun a : α => ∃ x ∉ C, ∃ n, Route H C n x (some a))
  have he (a) : a ∈ I ↔ ∃ x ∉ C, ∃ n, Route H C n x (some a) := by simp [I]
  have hn (x) (hx : x ∈ I) (i) (hi : i < P.length) (e : G.Adj x P[i]) :
      ¬H.Adj (some x) (cycPred C (some P[i])) ∧
      ¬H.Adj (some x) (cycSucc C (some P[i])) := by
    obtain ⟨a,ha,k,r⟩ := (he x).mp hx
    have hr := r.reached (source _ _ _)
    refine ⟨fun h => ?_,hr.separated s ha e⟩
    apply hr.separated s ha h
    rw [cycSucc_cycPred s.cycle.2.1 s.pos (by simp)]
    exact e
  refine ⟨I,?_,?_,?_,?_,?_⟩
  · intro a ha b hb h e
    exact s.joint_independent ((he a).mp ha) ((he b).mp hb)
      (fun he => h (Option.some.inj he)) e
  · intro x hx
    exact (he x).mpr ⟨some x,by simp [C,hx],0,.nil _⟩
  · intro x hx i hi hl hr
    obtain ⟨a,ha,k,r⟩ := (he x).mp hx
    exact (he _).mpr ⟨a,ha,k+1,r.append (slot s i hi hl hr)⟩
  · intro x hx i hi e
    obtain ⟨hl,hr⟩ := hn x hx i hi e
    rw [(neighbors s i hi).1] at hl
    rw [(neighbors s i hi).2] at hr
    constructor
    · by_contra! h
      have : i = 0 := by omega
      subst i
      exact hl trivial
    · by_contra! h
      have h0 : (i+2) % C.length = 0 := by
        rw [show i+2 = C.length by simp [C]; omega,Nat.mod_self]
      change ¬H.Adj (some x) (C[(i+2) % C.length]'(Nat.mod_lt _ s.pos)) at hr
      simp only [h0] at hr
      exact hr trivial
  · intro x hx i hi e
    have h := (hn x hx i (by omega) e).2
    rw [(neighbors s i (by omega)).2] at h
    change ¬H.Adj (some x) (C[(i+2) % C.length]'(Nat.mod_lt _ s.pos)) at h
    have hi' : i+2 < C.length := by simp [C]; omega
    simp only [Nat.mod_eq_of_lt hi'] at h
    simp only [C,List.getElem_cons_succ,List.getElem_map] at h
    exact h

theorem slots [Nontrivial α] (s : LongestChain G P) (hc : G.Connected)
    (hp : P.length ≤ 3 * vertexConnectivity G + 1 ∨
      Fintype.card α ≤ 3 * vertexConnectivity G + 3) :
    ∃ I, ClosedSlots G P I := by
  apply slots_of_augment
  rcases hp with hp|hp
  · exact s.short_augment hc hp
  · exact s.augment (s.two hc) fun _ h => h.dominating hc hp

end LongestChain
end WOW199
