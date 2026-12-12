/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.JointHops
public import WOW199.OutsideOrder

/-!
# Transferring simultaneous replacements to longest paths
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} {G : SimpleGraph α} {P : List α}

namespace LongestChain

lemma two [Nontrivial α] (h : LongestChain G P) (hc : G.Connected) : 2 ≤ P.length := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne α
  obtain ⟨p⟩ := hc x y
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons _ z _ e _ =>
    exact h.longest [x,z] (by simp [e.ne]) (.cons_cons e (.singleton _))

private lemma remove_none {L : List (Option α)} (h : none ∉ L) :
    ∃ Q : List α, L = Q.map some := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons a L ih =>
    cases a with
    | none => simp at h
    | some a =>
      obtain ⟨Q,rfl⟩ := ih (fun h' => h (List.mem_cons_of_mem _ h'))
      exact ⟨a::Q,rfl⟩

private lemma extract (s : LongestChain G P) {Q : List α}
    (hn : (Q.map some).Nodup) (hc : (Q.map some).IsChain (joinK1 G).Adj) :
    Q.length ≤ P.length ∧ Q.Nodup ∧ Q.IsChain G.Adj := by
  have h : Q.IsChain G.Adj := (List.isChain_map some).mp hc
  have h' := List.Nodup.of_map _ hn
  exact ⟨s.longest _ h' h,h',h⟩

private lemma open_cycle (s : LongestChain G P) {L : List (Option α)}
    (h : IsSimpleCycle (joinK1 G) L) :
    L.length ≤ P.length ∨
    (none ∈ L ∧ ∃ Q : List α, Q.Nodup ∧ Q.IsChain G.Adj ∧ Q.length ≤ P.length ∧
      Q.length+1 = L.length ∧ ∀ a, a ∈ Q → some a ∈ L) := by
  by_cases hn : none ∈ L
  · obtain ⟨M,hm,he,hl⟩ := rotate_cycle_at_mem h hn
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hm.2.1
    obtain ⟨Q,rfl⟩ := remove_none ha
    obtain ⟨h1,h2,h3⟩ := s.extract hb hm.2.2.1.of_cons
    refine .inr ⟨hn,Q,h2,h3,h1,by simpa using hl,fun a ha => (he _).mp ?_⟩
    simp [ha]
  · obtain ⟨Q,rfl⟩ := remove_none hn
    exact .inl (by simpa using (s.extract h.2.1 h.2.2.1).1)

theorem augment (s : LongestChain G P) (hp : 2 ≤ P.length)
    (hd : ∀ Q, LongestChain G Q → ∀ x y, G.Adj x y → x ∈ Q ∨ y ∈ Q) :
    DominatingLongest (joinK1 G) (none :: P.map some) := by
  have hm : P.map some ≠ [] := by simp [List.ne_nil_of_length_pos (by omega : 0 < P.length)]
  refine ⟨⟨by simp; omega,List.nodup_cons.mpr ⟨by simp,s.simple.map (Option.some_injective α)⟩,
    ?_,?_⟩,?_,?_⟩
  · apply ak3_isChain_cons_of_head hm
    · rw [List.head_map]; exact trivial
    · exact ak3_isChain_map some (fun _ _ h => h) s.chain
  · intro h
    rw [List.getLast_cons hm,List.getLast_map,List.head_cons]
    exact trivial
  · intro L hl
    rcases s.open_cycle hl with h|⟨_,Q,_,_,h,h',_⟩ <;> simp <;> omega
  · intro L hl he x y e
    simp only [List.length_cons,List.length_map] at he
    obtain h|⟨hn,Q,h1,h2,h3,h4,h5⟩ := s.open_cycle hl
    · omega
    have hq : LongestChain G Q := ⟨h1,h2,fun T ht ht' =>
      (s.longest T ht ht').trans (by omega)⟩
    cases x with
    | none => exact .inl hn
    | some x =>
      cases y with
      | none => exact .inr hn
      | some y => exact (hd Q hq x y e).imp (h5 _) (h5 _)

variable [DecidableEq α] [Fintype α] [Nontrivial α]

theorem short_augment (s : LongestChain G P) (hc : G.Connected)
    (hp : P.length ≤ 3 * vertexConnectivity G + 1) :
    DominatingLongest (joinK1 G) (none :: P.map some) := by
  apply s.augment (s.two hc)
  intro Q hq x y e
  by_contra! h
  have h1 := (hq.missed_edge hc h.1 h.2 e).1
  have := s.longest Q hq.simple hq.chain
  omega

end LongestChain
end WOW199
