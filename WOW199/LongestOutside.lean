/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.MaximalCut
public import WOW199.CycleSplice

/-!
# Shortening an exterior component by exchange on a longest path

Minimize the order of a nonempty union of exterior components over
all longest paths at once. This forces the minimizer to be connected
and rules out exchanges that use only part of it.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} {G : SimpleGraph α} {P L M N Q : List α} {R : Finset α}

structure LongestChain (G : SimpleGraph α) (P : List α) : Prop where
  simple : P.Nodup
  chain : P.IsChain G.Adj
  longest : ∀ Q : List α, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P.length

structure Outside (G : SimpleGraph α) (P : List α) (R : Finset α) : Prop where
  nonempty : R.Nonempty
  away : ∀ u ∈ R, u ∉ P
  closed : ∀ u ∈ R, ∀ v, G.Adj u v → v ∈ R ∨ v ∈ P

structure LeastOutside (G : SimpleGraph α) (P : List α) (R : Finset α) : Prop extends
    LongestChain G P, Outside G P R where
  least : ∀ Q S, LongestChain G Q → Outside G Q S → R.card ≤ S.card

theorem exists_longest_chain [Fintype α] (G : SimpleGraph α) : ∃ P, LongestChain G P := by
  classical
  let F := {n : ℕ | ∃ P : List α, P.Nodup ∧ P.IsChain G.Adj ∧ P.length = n}
  have h : F.Nonempty := ⟨0,[],by simp⟩
  have hb : BddAbove F := by
    refine ⟨Fintype.card α,?_⟩
    rintro _ ⟨P,hp,_,rfl⟩
    rw [← List.toFinset_card_of_nodup hp]
    exact card_le_univ _
  obtain ⟨P,hp,hc,he⟩ := Nat.sSup_mem h hb
  exact ⟨P,hp,hc,fun Q hq hq' => (le_csSup hb ⟨Q,hq,hq',rfl⟩).trans_eq he.symm⟩

theorem exists_least_outside [Fintype α] [DecidableEq α] [Nonempty α] (hn : ¬HasHamiltonianPath G) :
    ∃ P R, LeastOutside G P R := by
  classical
  let F := fun n => ∃ P R, LongestChain G P ∧ Outside G P R ∧ R.card = n
  obtain ⟨P,h⟩ := exists_longest_chain G
  have hp : ∃ v, v ∉ P := by
    by_contra! he
    exact hn (hasHamiltonianPath_of_chain P h.simple h.chain he)
  obtain ⟨v,hv⟩ := hp
  have ho : Outside G P P.toFinsetᶜ := by
    refine ⟨⟨v,by simpa⟩,fun u hu => by simpa using hu,fun _ _ w _ => ?_⟩
    simpa only [mem_compl,List.mem_toFinset] using (em (w ∈ P)).symm
  have hf : ∃ n, F n := ⟨_,P,_,h,ho,rfl⟩
  obtain ⟨L,R,hl,hr,he⟩ := Nat.find_spec hf
  exact ⟨L,R,⟨hl,hr,fun Q S hq hs => he.trans_le (Nat.find_min' hf ⟨Q,S,hq,hs,rfl⟩)⟩⟩

namespace LeastOutside

theorem connected [Fintype α] (s : LeastOutside G P R) :
    (G.induce (R : Set α)).Connected := by
  classical
  obtain ⟨v,hv⟩ := s.nonempty
  let S := Rᶜ
  let H := G.induce ((S : Set α)ᶜ)
  let c := H.connectedComponentMk ⟨v,by simpa [S]⟩
  let C := cutPart G S c
  have hs : C ⊆ R := fun u hu => by simpa [S] using (mem_cutPart.mp hu).choose
  have ho : Outside G P C := by
    refine ⟨⟨v,mem_cutPart.mpr ⟨by simpa [S],rfl⟩⟩,fun u hu => s.away u (hs hu),?_⟩
    intro u hu w e
    rcases s.closed u (hs hu) w e with hw | hw
    · obtain ⟨hu',he⟩ := mem_cutPart.mp hu
      have hw' : w ∉ S := by simpa [S]
      have he' : H.Adj ⟨w,hw'⟩ ⟨u,hu'⟩ := e.symm
      exact .inl (mem_cutPart.mpr ⟨hw',(ConnectedComponent.sound he'.reachable).trans he⟩)
    exact .inr hw
  have he := eq_of_subset_of_card_le hs (s.least _ _ s.toLongestChain ho)
  rw [← he]
  exact cutPart_connected _ _ _

end LeastOutside

/-- For arbitrary exterior components d is two. For a least exterior
component, the stronger tie rule allows d to be three. -/
structure ExteriorPath (G : SimpleGraph α) (P : List α) (R : Finset α) (d : ℕ) : Prop extends
    LongestChain G P, Outside G P R where
  connected : (G.induce (R : Set α)).Connected
  lower : 2 ≤ d
  upper : d ≤ 3
  strict : d = 3 → LeastOutside G P R

theorem LeastOutside.exterior [Fintype α] (s : LeastOutside G P R) : ExteriorPath G P R 3 :=
  ⟨s.toLongestChain,s.toOutside,s.connected,by decide,le_rfl,fun _ => s⟩

namespace ExteriorPath
variable {d : ℕ}

/-- Replace a sublist without contacts to R by a path in R. For d = 3,
in a tie the new sublist has to exhaust R, even if the old sublist is empty. -/
theorem exchange (s : ExteriorPath G P R d) (he : L ++ (M ++ N) = P)
    (hm : ∀ u ∈ R, ∀ v ∈ M, ¬G.Adj u v)
    (hq : Q ≠ []) (hn : Q.Nodup) (hs : ∀ u ∈ Q, u ∈ R)
    (hc : (L ++ (Q ++ N)).IsChain G.Adj) :
    Q.length ≤ M.length ∧ (d = 3 → Q.length = M.length → R.card ≤ Q.length) := by
  classical
  have hd : (L ++ (Q ++ N)).Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro v
    have hp := List.nodup_iff_count_le_one.mp s.simple v
    by_cases h : v ∈ Q
    · have hx := List.count_eq_zero_of_not_mem (s.away _ (hs _ h))
      have := List.nodup_iff_count_le_one.mp hn v
      rw [← he] at hx
      simp only [List.count_append] at hx ⊢
      omega
    · rw [← he] at hp
      simp only [List.count_append,List.count_eq_zero_of_not_mem h] at hp ⊢
      omega
  have hl := s.longest _ hd hc
  rw [← he] at hl
  simp only [List.length_append] at hl
  refine ⟨by omega,fun hd3 hl' => ?_⟩
  by_contra! h
  have hnq : Q.toFinset ⊆ R := fun _ hu => hs _ (List.mem_toFinset.mp hu)
  have hlt : Q.toFinset ⊂ R := Finset.ssubset_iff_subset_ne.mpr
    ⟨hnq,fun e => by rw [← e,List.toFinset_card_of_nodup hn] at h; omega⟩
  have ho : Outside G (L ++ (Q ++ N)) (R \ Q.toFinset) := by
    refine ⟨sdiff_nonempty.mpr (not_subset.mpr (exists_of_ssubset hlt)),?_,?_⟩
    · intro v hv
      obtain ⟨hr,hq'⟩ := mem_sdiff.mp hv
      have ha := s.away v hr
      rw [← he] at ha
      simp only [List.mem_append,List.mem_toFinset,not_or] at ha hq' ⊢
      exact ⟨ha.1,hq',ha.2.2⟩
    intro u hu v e
    have hur := (mem_sdiff.mp hu).1
    rcases s.closed u hur v e with hr | hp
    · by_cases hv : v ∈ Q
      · exact .inr (by simp [hv])
      exact .inl (mem_sdiff.mpr ⟨hr,by simpa⟩)
    rw [← he] at hp
    simp only [List.mem_append] at hp ⊢
    exact .inr (hp.imp_right fun h => .inr (h.resolve_left fun hv => hm u hur v hv e))
  have hm' : LongestChain G (L ++ (Q ++ N)) := by
    refine ⟨hd,hc,fun T ht ht' => (s.longest T ht ht').trans_eq ?_⟩
    rw [← he]
    simp [hl']
  have hc' := (s.strict hd3).least _ _ hm' ho
  rw [card_sdiff_of_subset hnq,List.toFinset_card_of_nodup hn] at hc'
  have := List.length_pos_of_ne_nil hq
  omega

end ExteriorPath
end WOW199
