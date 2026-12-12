/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.OutsideCut

/-!
# Longest path order and the smallest exterior component

No hypothesis on induced trees is used in these estimates.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {P : List α} {R : Finset α}

open ExteriorPath

theorem ExteriorPath.order {d : ℕ} (s : ExteriorPath G P R d) (hc : G.Connected)
    (hr : d ≤ R.card) :
    (d-1) * (positions G P R).card + 2 * vertexConnectivity G + d ≤ P.length := by
  let U := positions G P R
  have hl := s.lower
  have hne : U.Nonempty := card_pos.mp
    ((one_le_vertexConnectivity_of_connected hc).trans (s.contacts (by omega)))
  have hb (i) (hi : i ∈ U) : d ≤ i ∧ i+d < P.length := by
    have := s.margins (by omega) (position.mp hi)
    omega
  have hg (i) (hi : i ∈ U) (j) (hj : j ∈ U) (h : i < j) : i+(d-1) < j := by
    have := s.separate (position.mp hi) (position.mp hj) h
    omega
  have he := OutsideCount.shortest_gaps d hl hne hb hg
  have hd : 2 * vertexConnectivity G + (U.filter fun i => i+d ∈ U).card ≤ 2 * U.card :=
    s.short_gaps hr
  rw [show d+1 = d-1+2 by omega,add_mul] at he
  change (d-1) * U.card + 2 * vertexConnectivity G + d ≤ P.length
  omega

omit [Nontrivial α] in
/-- Each connected component outside any longest path, with no
secondary minimality condition. -/
theorem LongestChain.component (h : LongestChain G P)
    (c : (G.induce ((P.toFinset : Set α)ᶜ)).ConnectedComponent) :
    ExteriorPath G P (cutPart G P.toFinset c) 2 := by
  obtain ⟨v⟩ := (cutPart_connected G P.toFinset c).nonempty
  refine ⟨h,⟨⟨v.val,v.2⟩,?_,?_⟩,cutPart_connected _ _ _,le_rfl,by decide,by simp⟩
  · exact fun u hu he => (mem_cutPart.mp hu).choose (List.mem_toFinset.mpr he)
  intro u hu w e
  apply or_iff_not_imp_right.mpr
  intro hw
  obtain ⟨hu',he⟩ := mem_cutPart.mp hu
  have hw' : w ∉ P.toFinset := by simpa
  have he' : (G.induce ((P.toFinset : Set α)ᶜ)).Adj ⟨w,hw'⟩ ⟨u,hu'⟩ := e.symm
  exact mem_cutPart.mpr ⟨hw',(ConnectedComponent.sound he'.reachable).trans he⟩

/-- A longest path missing both ends of an edge has order at least
3κ+2. The proof only needs connectivity. -/
theorem LongestChain.missed_edge (h : LongestChain G P) (hc : G.Connected)
    {x y : α} (hx : x ∉ P) (hy : y ∉ P) (e : G.Adj x y) :
    3*vertexConnectivity G + 2 ≤ P.length ∧ P.length + 2 ≤ Fintype.card α := by
  let H := G.induce ((P.toFinset : Set α)ᶜ)
  have hx' : x ∉ P.toFinset := by simpa
  have hy' : y ∉ P.toFinset := by simpa
  let c := H.connectedComponentMk ⟨x,hx'⟩
  let R := cutPart G P.toFinset c
  have hs : ExteriorPath G P R 2 := h.component c
  have e' : H.Adj ⟨y,hy'⟩ ⟨x,hx'⟩ := e.symm
  have hr : 2 ≤ R.card := by
    apply one_lt_card.mpr
    exact ⟨x,mem_cutPart.mpr ⟨hx',rfl⟩,y,mem_cutPart.mpr
      ⟨hy',ConnectedComponent.sound e'.reachable⟩,e.ne⟩
  have h1 := hs.contacts hr
  have h2 := hs.order hc hr
  have hd : Disjoint P.toFinset R :=
    Finset.disjoint_left.mpr fun _ h h' => hs.away _ h' (List.mem_toFinset.mp h)
  have hu := card_le_univ (P.toFinset ∪ R)
  rw [card_union_of_disjoint hd,List.toFinset_card_of_nodup h.simple] at hu
  omega

theorem LongestChain.dominating (h : LongestChain G P) (hc : G.Connected)
    (hs : Fintype.card α ≤ 3*vertexConnectivity G + 3) :
    ∀ x y, G.Adj x y → x ∈ P ∨ y ∈ P := by
  intro x y e
  by_contra! hxy
  have := h.missed_edge hc hxy.1 hxy.2 e
  omega

namespace LeastOutside

omit [Nontrivial α] in
theorem total (s : LeastOutside G P R) : P.length + R.card ≤ Fintype.card α := by
  have hd : Disjoint P.toFinset R :=
    Finset.disjoint_left.mpr fun _ h h' => s.away _ h' (List.mem_toFinset.mp h)
  rw [← List.toFinset_card_of_nodup s.simple,← card_union_of_disjoint hd]
  exact card_le_univ _

theorem order_two (s : LeastOutside G P R) (hc : G.Connected) (hr : 2 ≤ R.card) :
    3 * (positions G P R).card + 2 ≤ P.length := by
  apply OutsideCount.three
  · exact card_pos.mp ((one_le_vertexConnectivity_of_connected hc).trans (s.exterior.contacts hr))
  · intro i hi
    have := s.exterior.margins hr (position.mp hi)
    omega
  · intro i hi j hj h
    have := s.exterior.separate (position.mp hi) (position.mp hj) h
    omega

theorem order_three (s : LeastOutside G P R) (hc : G.Connected) (hr : 3 ≤ R.card) :
    2 * (positions G P R).card + 2 * vertexConnectivity G + 3 ≤ P.length :=
  s.exterior.order hc hr

theorem alternatives (s : LeastOutside G P R) (hc : G.Connected) :
    R.card = 1 ∨ (R.card = 2 ∧ 3*vertexConnectivity G + 2 ≤ P.length) ∨
      (3 ≤ R.card ∧ 4*vertexConnectivity G + 3 ≤ P.length) := by
  have h := card_pos.mpr s.nonempty
  by_cases hr : 2 ≤ R.card
  · have hk := s.exterior.contacts hr
    rcases hr.eq_or_lt with he|he
    · have := s.order_two hc hr
      omega
    · have := s.order_three hc he
      omega
  · omega

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
theorem isolated (s : LeastOutside G P R) (hr : R.card = 1) :
    ∃ x, x ∉ P ∧ ∀ y, G.Adj x y → y ∈ P := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp hr
  have h := mem_singleton_self x
  exact ⟨x,s.away _ h,fun y e => (s.closed x h y e).resolve_left
    (fun hy => e.ne (mem_singleton.mp hy).symm)⟩

end LeastOutside

/-- The exterior component is smallest over all longest paths, not
just the chosen path. This result applies to every nontraceable
connected graph. -/
theorem longest_path_exterior (hc : G.Connected) (hn : ¬HasHamiltonianPath G) :
    ∃ (P : List α) (R : Finset α), LeastOutside G P R ∧ (G.induce (R : Set α)).Connected ∧
      (R.card = 1 ∨ (R.card = 2 ∧ 3*vertexConnectivity G + 2 ≤ P.length) ∨
        (3 ≤ R.card ∧ 4*vertexConnectivity G + 3 ≤ P.length)) := by
  obtain ⟨P,R,s⟩ := exists_least_outside hn
  exact ⟨P,R,s,s.connected,s.alternatives hc⟩

theorem longest_path_isolated (hc : G.Connected) (hn : ¬HasHamiltonianPath G)
    (hs : Fintype.card α ≤ 3*vertexConnectivity G + 3) :
    ∃ (P : List α) (x : α), LongestChain G P ∧ x ∉ P ∧ ∀ y, G.Adj x y → y ∈ P := by
  obtain ⟨P,R,s⟩ := exists_least_outside hn
  have h := s.alternatives hc
  have := s.total
  obtain ⟨x,hx,he⟩ := s.isolated (by omega)
  exact ⟨P,x,s.toLongestChain,hx,he⟩

end WOW199
