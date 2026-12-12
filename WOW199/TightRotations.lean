/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.Expansion

/-!
# Two rotations at a fixed endpoint

A path is indexed from 0 to n. Reversing a prefix is an involution on the
indices. If all available starts fit in a set of size at most the minimum
degree, every available start must be exposed by a single rotation of
every path. Two rotations then control gaps between available starts.
-/

@[expose] public section
namespace WOW199.Rotation
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} {G : SimpleGraph α} {B : Finset α} {x : α} {n : ℕ}

structure Path (G : SimpleGraph α) (B : Finset α) (x : α) (n : ℕ) where
  v : ℕ → α
  inj : ∀ {i j}, i ≤ n → j ≤ n → v i = v j → i = j
  mem : ∀ i, i ≤ n → v i ∈ B
  onto : ∀ y ∈ B, ∃ i ≤ n, v i = y
  last : v n = x
  step : ∀ i, i < n → G.Adj (v i) (v (i+1))

def rev (j i : ℕ) := if i ≤ j then j-i else i

lemma rev_rev (j i : ℕ) : rev j (rev j i) = i := by
  unfold rev
  split_ifs <;> omega

lemma rev_le {i j n : ℕ} (hj : j ≤ n) (hi : i ≤ n) : rev j i ≤ n := by
  unfold rev
  split <;> omega

def Path.rotate (p : Path G B x n) {j : ℕ} (hj : j < n)
    (ha : G.Adj (p.v 0) (p.v (j+1))) : Path G B x n where
  v i := p.v (rev j i)
  inj := by
    intro i l hi hl h
    have e := p.inj (rev_le hj.le hi) (rev_le hj.le hl) h
    simpa only [rev_rev] using congrArg (rev j) e
  mem := fun i hi => p.mem _ (rev_le hj.le hi)
  onto := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := p.onto y hy
    exact ⟨rev j i,rev_le hj.le hi,by rw [rev_rev]⟩
  last := by rw [rev,ite_eq_right (by omega),p.last]
  step := by
    intro i hi
    rcases lt_trichotomy i j with h | rfl | h
    · rw [rev,rev,ite_eq_left h.le,ite_eq_left (by omega),
        show j-i = j-(i+1)+1 by omega]
      exact (p.step _ (by omega)).symm
    · simpa [rev] using ha
    · simpa [rev,show ¬ i ≤ j by omega,show ¬ i+1 ≤ j by omega] using p.step i hi

variable [Fintype α] {F : Finset α} {k : ℕ}

/-- F can initially be any upper bound on the set of possible starts. -/
structure Tight (G : SimpleGraph α) (B : Finset α) (x : α) (n k : ℕ) (F : Finset α) : Prop where
  pos : 3 ≤ k
  bound : F.card ≤ k
  allow : ∀ p : Path G B x n, p.v 0 ∈ F
  sub : F ⊆ B
  fixed : x ∉ F
  inside : ∀ u ∈ F, ∀ v, G.Adj u v → v ∈ B
  deg : ∀ u ∈ F, k ≤ (univ.filter (G.Adj u)).card

noncomputable def Path.pivots (p : Path G B x n) : Finset ℕ :=
  (range n).filter (fun i => G.Adj (p.v 0) (p.v (i+1)))

lemma Path.pivot_count [DecidableEq α] (p : Path G B x n)
    (hnb : ∀ y, G.Adj (p.v 0) y → y ∈ B) :
    (p.pivots.image p.v).card = (univ.filter (G.Adj (p.v 0))).card := by
  let I := p.pivots
  have hi {i} (h : i ∈ I) : i < n := mem_range.mp (mem_filter.mp h).1
  have h1 : I.card = (univ.filter (G.Adj (p.v 0))).card := by
    apply card_bij (fun i _ => p.v (i+1))
    · exact fun i h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · intro i h j h' he
      exact Nat.succ.inj (p.inj (hi h) (hi h') he)
    · intro y hy
      have hadj := (mem_filter.mp hy).2
      obtain ⟨i,hi,rfl⟩ := p.onto y (hnb y hadj)
      cases i with
      | zero => exact (hadj.ne rfl).elim
      | succ i => exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hadj⟩,rfl⟩
  have h2 : (I.image p.v).card = I.card := card_image_of_injOn
    (fun _ h _ h' he => p.inj (hi h).le (hi h').le he)
  exact h2.trans h1

namespace Tight

lemma rotation (s : Tight G B x n k F) (p : Path G B x n)
    (i : ℕ) (hi : i < n) (ha : G.Adj (p.v 0) (p.v (i+1))) : p.v i ∈ F := by
  have h := s.allow (p.rotate hi ha)
  change p.v (rev i 0) ∈ F at h
  simpa [rev] using h

variable [DecidableEq α]

lemma count (s : Tight G B x n k F) (p : Path G B x n) :
    (univ.filter (G.Adj (p.v 0))).card = F.card ∧ F.card = k ∧
    ∀ i < n, p.v i ∈ F → G.Adj (p.v 0) (p.v (i+1)) := by
  let I := p.pivots
  have hi {i} (h : i ∈ I) : i < n := mem_range.mp (mem_filter.mp h).1
  have h2 : (I.image p.v).card = (univ.filter (G.Adj (p.v 0))).card :=
    p.pivot_count (s.inside _ (s.allow p))
  have hs : I.image p.v ⊆ F := by
    intro v hv
    obtain ⟨i,h,rfl⟩ := mem_image.mp hv
    exact s.rotation p i (hi h) (mem_filter.mp h).2
  have := s.deg _ (s.allow p)
  have := s.bound
  have := card_le_card hs
  have heq := eq_of_subset_of_card_le hs (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro i hil h
  rw [← heq] at h
  obtain ⟨j,hj,hji⟩ := mem_image.mp h
  have e := p.inj (hi hj).le hil.le hji
  exact e ▸ (mem_filter.mp hj).2

omit [DecidableEq α] in
lemma before_end (s : Tight G B x n k F) (p : Path G B x n)
    {i : ℕ} (hi : i ≤ n) (hf : p.v i ∈ F) : i < n := by
  refine lt_of_le_of_ne hi ?_
  rintro rfl
  exact s.fixed (p.last ▸ hf)

lemma pair (s : Tight G B x n k F) (p : Path G B x n) :
    ∃ j r, 0 < j ∧ j < r ∧ r < n ∧ p.v j ∈ F ∧ p.v r ∈ F := by
  have hcard : 1 < (F.erase (p.v 0)).card := by
    rw [card_erase_of_mem (s.allow p),(s.count p).2.1]
    have := s.pos
    omega
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hcard
  obtain ⟨hu',hu⟩ := mem_erase.mp hu
  obtain ⟨hv',hv⟩ := mem_erase.mp hv
  obtain ⟨i,hi,rfl⟩ := p.onto _ (s.sub hu)
  obtain ⟨j,hj,rfl⟩ := p.onto _ (s.sub hv)
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun he => hu' (congrArg p.v he)
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun he => hv' (congrArg p.v he)
  rcases lt_or_gt_of_ne (show i ≠ j from fun h => hne (congrArg p.v h)) with h | h
  · exact ⟨i,j,hi0,h,s.before_end p hj hv,hu,hv⟩
  · exact ⟨j,i,hj0,h,s.before_end p hi hu,hv,hu⟩

/-- Reverse first through j and then through r. In this order the old
first vertex is followed by the old second vertex. This forces an edge
from the r-th vertex to the old second vertex. Reversing only through r
now exposes the old third vertex. -/
theorem third (s : Tight G B x n k F) (p : Path G B x n) : p.v 2 ∈ F := by
  obtain ⟨j,r,hj,hjr,hr,hjf,hrf⟩ := s.pair p
  let q := p.rotate (hjr.trans hr) ((s.count p).2.2 j (hjr.trans hr) hjf)
  have hqr : q.v r ∈ F := by
    change p.v (rev j r) ∈ F
    rwa [rev,ite_eq_right (by omega)]
  let u := q.rotate hr ((s.count q).2.2 r hr hqr)
  have huf : u.v (r-j) ∈ F := by
    change p.v (rev j (rev r (r-j))) ∈ F
    rw [show rev j (rev r (r-j)) = 0 by unfold rev; split_ifs <;> omega]
    exact s.allow p
  have he := (s.count u).2.2 (r-j) (by omega) huf
  change G.Adj (p.v (rev j (rev r 0))) (p.v (rev j (rev r (r-j+1)))) at he
  rw [show rev j (rev r 0) = r by unfold rev; split_ifs <;> omega,
    show rev j (rev r (r-j+1)) = 1 by unfold rev; split_ifs <;> omega] at he
  let w := p.rotate hr ((s.count p).2.2 r hr hrf)
  have he' : G.Adj (w.v 0) (w.v (r-2+1)) := by
    change G.Adj (p.v (rev r 0)) (p.v (rev r (r-2+1)))
    rwa [show rev r 0 = r by simp [rev],
      show rev r (r-2+1) = 1 by unfold rev; split <;> omega]
  have h := s.rotation w (r-2) (by omega) he'
  change p.v (rev r (r-2)) ∈ F at h
  rwa [show rev r (r-2) = 2 by unfold rev; split <;> omega] at h

lemma step_back (s : Tight G B x n k F) (p : Path G B x n) {j : ℕ}
    (hj : j < n) (hf : p.v j ∈ F) (hj2 : 2 ≤ j) : p.v (j-2) ∈ F := by
  have h := s.third (p.rotate hj ((s.count p).2.2 j hj hf))
  change p.v (rev j 2) ∈ F at h
  rwa [rev,ite_eq_left hj2] at h

/-- Every external neighbor of a possible start is a neighbor of the
original start. This accounts for pivots on both sides of the new start. -/
theorem external (s : Tight G B x n k F) (p : Path G B x n)
    {u v : α} (hu : u ∈ F) (hv : v ∉ F) (he : G.Adj u v) :
    G.Adj (p.v 0) v := by
  obtain ⟨j,hj,rfl⟩ := p.onto u (s.sub hu)
  obtain ⟨i,hi,rfl⟩ := p.onto v (s.inside _ hu v he)
  have hj' := s.before_end p hj hu
  let q := p.rotate hj' ((s.count p).2.2 _ hj' hu)
  have hq : q.v 0 = p.v j := by change p.v (rev j 0) = _; simp [rev]
  have hne : i ≠ j := fun h => he.ne (congrArg p.v h.symm)
  rcases lt_or_gt_of_ne hne with h | h
  · have hq' : q.v (j-i-1+1) = p.v i := by
      change p.v (rev j (j-i-1+1)) = _
      rw [show rev j (j-i-1+1) = i by unfold rev; split <;> omega]
    have hc := s.rotation q (j-i-1) (by omega) (by rwa [hq,hq'])
    change p.v (rev j (j-i-1)) ∈ F at hc
    rw [show rev j (j-i-1) = i+1 by unfold rev; split <;> omega] at hc
    have hi0 : i ≠ 0 := by rintro rfl; exact hv (s.allow p)
    have hb := s.step_back p (show i+1 < n by omega) hc (by omega)
    have hh := (s.count p).2.2 (i+1-2) (by omega) hb
    rwa [show i+1-2+1 = i by omega] at hh
  · have hq' : q.v (i-1+1) = p.v i := by
      change p.v (rev j (i-1+1)) = _
      rw [show rev j (i-1+1) = i by unfold rev; split <;> omega]
    have hc := s.rotation q (i-1) (by omega) (by rwa [hq,hq'])
    have hf : p.v (i-1) ∈ F := by
      by_cases h' : i-1 = j
      · rwa [h']
      change p.v (rev j (i-1)) ∈ F at hc
      rwa [rev,ite_eq_right (by omega)] at hc
    have hh := (s.count p).2.2 (i-1) (by omega) hf
    rwa [show i-1+1 = i by omega] at hh

end Tight

end WOW199.Rotation
