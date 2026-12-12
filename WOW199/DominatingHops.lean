/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.WoodallHopping

/-!
# Hopping sets when every longest cycle meets every edge

All levels are allowed. The single-source hopping lemma prevents
consecutive contacts at each level and suffices for the fixed-point
properties used here.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C : List α}

structure DominatingLongest (G : SimpleGraph α) (C : List α) : Prop where
  cycle : IsSimpleCycle G C
  longest : ∀ L, IsSimpleCycle G L → L.length ≤ C.length
  cover : ∀ L, IsSimpleCycle G L → L.length = C.length → ∀ a b, G.Adj a b → a ∈ L ∨ b ∈ L

namespace DominatingLongest

variable {a b x : α}

omit [DecidableEq α] in
lemma outside (s : DominatingLongest G C) (hx : x ∉ C) (e : G.Adj x a) : a ∈ C :=
  (s.cover C s.cycle rfl _ _ e).resolve_left hx

omit [DecidableEq α] in
lemma pos (s : DominatingLongest G C) : 0 < C.length := by
  have := s.cycle.1
  omega

variable [Fintype α]

private lemma count (s : DominatingLongest G C) (L : List α) (hl : IsSimpleCycle G L)
    (he : L.length = C.length) :
    Nat.card (G.induce ((L.toFinset : Set α)ᶜ)).ConnectedComponent + C.length =
      Fintype.card α := by
  let H := G.induce ((L.toFinset : Set α)ᶜ)
  have h : Function.Bijective H.connectedComponentMk := by
    refine ⟨fun u v h => ?_,Quot.exists_rep⟩
    obtain ⟨p⟩ := ConnectedComponent.exact h
    cases p with
    | nil => rfl
    | @cons _ w _ e _ =>
      rcases s.cover L hl he _ _ e with h1|h2
      · exact (u.2 (List.mem_toFinset.mpr h1)).elim
      · exact (w.2 (List.mem_toFinset.mpr h2)).elim
  rw [← Nat.card_congr (Equiv.ofBijective _ h)]
  have e : ((L.toFinset : Set α)ᶜ) = (↑(L.toFinsetᶜ) : Set α) := by
    ext; simp
  rw [e,Nat.card_eq_fintype_card]
  have hc := card_compl_add_card L.toFinset
  rw [List.toFinset_card_of_nodup hl.2.1,he] at hc
  exact (congrArg (· + C.length) (Fintype.card_coe L.toFinsetᶜ)).trans hc

theorem levels (s : DominatingLongest G C) (hx : x ∉ C) (k : ℕ) :
    hopX G C x k ⊆ C.toFinset ∧ ∀ u ∈ hopX G C x k, cycSucc C u ∉ hopX G C x k := by
  apply woodall_hopping_levels s.cycle s.longest _ hx (fun _ => s.outside hx) k
  intro L hl he
  have h1 := s.count C s.cycle rfl
  have h2 := s.count L hl he
  omega

/-- Include the initial exterior vertex. -/
def Reached (G : SimpleGraph α) (C : List α) (x a : α) : Prop :=
  ∃ k, a ∈ insert x (hopY G C x k)

theorem source (G : SimpleGraph α) (C : List α) (x : α) : Reached G C x x :=
  ⟨0,mem_insert_self _ _⟩

lemma Reached.contact (s : DominatingLongest G C) (hx : x ∉ C)
    (h : Reached G C x a) (e : G.Adj a b) : b ∈ C := by
  obtain ⟨k,h⟩ := h
  exact List.mem_toFinset.mp ((s.levels hx (k+1)).1 (mem_hopX_succ.mpr ⟨a,h,e⟩))

theorem independent (s : DominatingLongest G C) (hx : x ∉ C)
    (ha : Reached G C x a) (hb : Reached G C x b) : ¬G.Adj a b := by
  intro e
  have hbc := ha.contact s hx e
  obtain ⟨k,ha⟩ := ha
  obtain ⟨l,hb⟩ := hb
  let n := k+l
  have hu : b ∈ hopX G C x (n+1) := mem_hopX_succ.mpr ⟨a,
    insert_subset_insert x (hopY_mono G C x (by unfold n; omega : k ≤ n)) ha,e⟩
  have he : b ≠ x := fun h => hx (h ▸ hbc)
  have hv : b ∈ hopY G C x (n+1) :=
    hopY_mono G C x (by unfold n; omega : l ≤ n+1) ((mem_insert.mp hb).resolve_left he)
  exact (s.levels hx _).2 _ hu (mem_hopY_succ.mp hv).2.2

/-- The same vertex a can replace b if it sees both cyclic neighbors. -/
def CanReplace (G : SimpleGraph α) (C : List α) (a b : α) : Prop :=
  b ∈ C ∧ G.Adj a (cycPred C b) ∧ G.Adj a (cycSucc C b)

theorem Reached.step (h : Reached G C x a) (e : CanReplace G C a b) : Reached G C x b := by
  obtain ⟨k,h⟩ := h
  exact ⟨k+1,mem_insert_of_mem (mem_hopY_succ.mpr ⟨e.1,
    mem_hopX_succ.mpr ⟨a,h,e.2.1⟩,mem_hopX_succ.mpr ⟨a,h,e.2.2⟩⟩)⟩

end DominatingLongest
end WOW199
