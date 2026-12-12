/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import Mathlib.Tactic.Linarith

/-!
# A labeled form of a minimal Tutte obstruction

Label each vertex by a color, or leave it uncolored (deleted).
Neighbors that both have a color must agree. In a violating labeling
with as few deletions as possible every deleted vertex sees at least
three distinct colors. Restoring a vertex with only two colors in its
neighborhood and merging those colors loses at most one odd class.
-/

@[expose] public section

namespace WOW199.Factor
open SimpleGraph Finset

universe u
variable {V : Type u} {ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

def count (f : V → Option ι) (c : Option ι) : ℕ :=
  ∑ v, if f v = c then 1 else 0

structure Bad (G : SimpleGraph V) (f : V → Option ι) : Prop where
  agree : ∀ x y, G.Adj x y → f x = none ∨ f y = none ∨ f x = f y
  deficit : count f none < ∑ i, (count f (some i)) % 2

structure Reduced (G : SimpleGraph V) (f : V → Option ι) : Prop extends Bad G f where
  rich : ∀ x, f x = none → ∀ i j : ι,
    ¬ ∀ y, G.Adj x y → f y = none ∨ f y = some i ∨ f y = some j

private lemma odd_loss (f g : V → Option ι) (i j : ι)
    (hout : ∀ a, a ≠ i → a ≠ j → count f (some a) = count g (some a))
    (hjoin : i ≠ j → count g (some i) = count f (some i) + count f (some j) + 1) :
    (∑ a, count f (some a) % 2) ≤ (∑ a, count g (some a) % 2) + 1 := by
  let A : Finset ι := {i,j}
  have he : (∑ a ∈ univ \ A, count f (some a) % 2) =
      ∑ a ∈ univ \ A, count g (some a) % 2 := by
    apply sum_congr rfl
    intro a ha
    have hn : a ≠ i ∧ a ≠ j := by simpa [A] using (mem_sdiff.mp ha).2
    rw [hout a hn.1 hn.2]
  have hl : (∑ a ∈ A, count f (some a) % 2) ≤ (∑ a ∈ A, count g (some a) % 2) + 1 := by
    by_cases h : i = j
    · subst j
      simp only [A,insert_eq_of_mem (mem_singleton_self _),sum_singleton]
      omega
    · rw [sum_pair h,sum_pair h,hjoin h]
      omega
  rw [← sum_sdiff (subset_univ A),he]
  exact (Nat.add_le_add_left hl _).trans_eq (by rw [← add_assoc,sum_sdiff (subset_univ A)])

private lemma reduce {G : SimpleGraph V} {f : V → Option ι} (h : Bad G f) :
    ∃ g : V → Option ι, Reduced G g := by
  classical
  let U := univ.filter (Bad G : (V → Option ι) → Prop)
  obtain ⟨g,hg,hmin⟩ := exists_min_image U (fun g => count g none)
    ⟨f,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hb := (mem_filter.mp hg).2
  refine ⟨g,hb,?_⟩
  intro x hx i j hxy
  let r (a : Option ι) := if a = some j then some i else a
  let l (v : V) := if v = x then some i else r (g v)
  have hl (y : V) (hy : G.Adj x y) : l y = none ∨ l y = some i := by
    rcases hxy y hy with h0|h0|h0 <;> simp [l,r,h0,hy.ne.symm]
  have ha (y z : V) (hyz : G.Adj y z) : l y = none ∨ l z = none ∨ l y = l z := by
    by_cases hy : y = x
    · subst y
      simpa [l,r,hyz.ne.symm,eq_comm] using hl z hyz
    by_cases hz : z = x
    · subst z
      simpa [l,r,hy] using hl y hyz.symm
    rcases hb.agree _ _ hyz with h0|h0|h0 <;> simp [l,r,hy,hz,h0]
  have hc : count g none = count l none + 1 := by
    have h1 : (∑ v, if v = x then 1 else 0 : ℕ) = 1 := by simp
    unfold count
    rw [← h1,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases he : v = x
    · subst v; simp [hx,l]
    · by_cases hh : g v = some j <;> simp [l,r,he,hh]
  have ho : ∀ a, a ≠ i → a ≠ j → count g (some a) = count l (some a) := by
    intro a hai haj
    apply sum_congr rfl
    intro v _
    by_cases he : v = x
    · subst v; simp [hx,l,hai.symm]
    by_cases hh : g v = some j
    · simp [l,r,he,hh,hai.symm,haj.symm]
    · simp [l,r,he,hh]
  have hj (hij : i ≠ j) : count l (some i) = count g (some i) + count g (some j) + 1 := by
    have h1 : (∑ v, if v = x then 1 else 0 : ℕ) = 1 := by simp
    unfold count
    rw [← sum_add_distrib,← h1,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases he : v = x
    · subst v; simp [l,hx]
    by_cases hh : g v = some j
    · simp [l,r,he,hh,hij.symm]
    · simp [l,r,he,hh]
  have hl' : Bad G l := ⟨ha,by have := hb.deficit; have := odd_loss g l i j ho hj; omega⟩
  have := hmin l (mem_filter.mpr ⟨mem_univ _,hl'⟩)
  omega

/-- It suffices to rule out reduced labeled obstructions. -/
theorem matching_of_no_reduced (G : SimpleGraph V)
    (hr : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (f : V → Option ι), ¬ Reduced G f) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply SimpleGraph.tutte.mpr
  intro U hv
  let H := ((⊤ : G.Subgraph).deleteVerts U).coe
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hh : U.ncard < H.oddComponents.ncard := hv
  obtain ⟨i,_⟩ := Set.nonempty_of_ncard_ne_zero (by omega : H.oddComponents.ncard ≠ 0)
  let : Nonempty H.ConnectedComponent := ⟨i⟩
  let f (v : V) := if hv : v ∈ U then none else
    some (H.connectedComponentMk ⟨v,show v ∈ (Set.univ : Set V) \ U from ⟨Set.mem_univ _,hv⟩⟩)
  have ha (x y : V) (hxy : G.Adj x y) : f x = none ∨ f y = none ∨ f x = f y := by
    by_cases hx : x ∈ U
    · simp [f,hx]
    by_cases hy : y ∈ U
    · simp [f,hy]
    right; right
    simp only [f,hx,hy,↓reduceDIte]
    apply congrArg some
    apply ConnectedComponent.sound
    apply Adj.reachable
    exact Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ _,hx,Set.mem_univ _,hy,hxy⟩
  have hc : count f none = U.ncard := by
    rw [count,← card_filter,Set.ncard_eq_toFinset_card']
    congr 1
    ext v
    by_cases h : v ∈ U <;> simp [f,h]
  have he (c : H.ConnectedComponent) : count f (some c) = c.supp.ncard := by
    rw [count,← card_filter,Set.ncard_eq_toFinset_card']
    symm
    apply card_bij (fun v _ => v.1)
    · intro v hv'
      have heq : H.connectedComponentMk v = c := Set.mem_toFinset.mp hv'
      exact mem_filter.mpr ⟨mem_univ _,by simp [f,show v.1 ∉ U from v.2.2,heq]⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro v hv'
      have h := (mem_filter.mp hv').2
      by_cases hvu : v ∈ U
      · simp [f,hvu] at h
      · simp only [f,hvu,↓reduceDIte,Option.some.injEq] at h
        exact ⟨⟨v,⟨Set.mem_univ _,hvu⟩⟩,Set.mem_toFinset.mpr h,rfl⟩
  have ho : H.oddComponents.ncard = ∑ c, count f (some c) % 2 := by
    rw [Set.ncard_eq_toFinset_card']
    have heq : H.oddComponents.toFinset = univ.filter fun c => Odd c.supp.ncard := by
      ext c; simp [oddComponents]
    rw [heq,card_filter]
    apply sum_congr rfl
    intro c _
    simp only [he,Nat.odd_iff]
    split <;> omega
  rw [← hc,ho] at hh
  obtain ⟨g,hg⟩ := reduce (f := f) (G := G) ⟨ha,hh⟩
  exact hr g hg

end WOW199.Factor
