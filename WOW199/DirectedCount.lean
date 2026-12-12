/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import WOW199.DirectedCycle

/-!
# Counting vertices outside a longest directed cycle

The minimum outdegree is k−1 and the maximum indegree is k.
A marked vertex has indegree at most k−1. Missing arcs among the
outside vertices and marks on the cycle both strengthen the count.
-/

@[expose] public section

namespace WOW199.Directed
open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] [Fintype X] {R : X → X → Prop}
    {k : ℕ} {A B : Finset X}

private lemma outside (p : X → Prop) [DecidablePred p] {v : X}
    (hv : v ∉ A) (hn : ¬p v) (u : ℕ) (hu : u = 0 ∨
      (u = 1 ∧ ∃ w ∉ A, w ≠ v ∧ ¬p w)) :
    (univ.filter p).card + 1 + u ≤ (A.filter p).card + Aᶜ.card := by
  have he : (univ.filter p).card = (A.filter p).card + (Aᶜ.filter p).card := by
    rw [← card_union_of_disjoint (disjoint_compl_right.mono (filter_subset _ _) (filter_subset _ _)),
      ← filter_union,union_compl]
  have hv' : v ∉ Aᶜ.filter p := fun h => hn (mem_filter.mp h).2
  have hs : insert v (Aᶜ.filter p) ⊆ Aᶜ := insert_subset (mem_compl.mpr hv) (filter_subset _ _)
  rcases hu with rfl|⟨rfl,w,hw,hne,hp⟩
  · have h := card_le_card hs
    rw [card_insert_of_notMem hv'] at h
    omega
  · have hw' : w ∉ insert v (Aᶜ.filter p) := by simp [hne,hp]
    have h := card_le_card (insert_subset (mem_compl.mpr hw) hs)
    rw [card_insert_of_notMem hw',card_insert_of_notMem hv'] at h
    omega

omit [DecidableEq X] in
private lemma balance (R : X → X → Prop) :
    ∑ v, (univ.filter (R · v)).card = ∑ v, (univ.filter (R v)).card := by
  simp only [card_filter]
  rw [sum_comm]

/-- Count missed insertions, retaining the gain at each marked vertex on
the complement of T and at outside vertices missing a pair of opposite arcs. -/
theorem count_on (M : X → ℕ) (hloop : ∀ x, ¬R x x)
    (hout : ∀ x, k ≤ (univ.filter (R x)).card + 1)
    (hin : ∀ x, (univ.filter (R · x)).card + M x ≤ k)
    (hins : ∀ v ∉ A, (A.filter (R · v)).card + (A.filter (R v)).card ≤ A.card)
    (T : Finset X) (ht : T ⊆ Aᶜ) (P : Finset X) (hp : P ⊆ T)
    (hmiss : ∀ v ∈ P, ∃ w ∉ A, w ≠ v ∧ ¬R v w ∧ ¬R w v) :
    let r := Aᶜ.card
    let n := Fintype.card X
    T.card*(2*k+1) + (∑ v ∈ Tᶜ, M v) + 2*P.card ≤ n + T.card*(n+r) := by
  intro r n
  let d := fun v => (univ.filter (R · v)).card
  have h₁ : ∑ v ∈ Tᶜ, d v + (∑ v ∈ Tᶜ, M v) ≤ Tᶜ.card*k := by
    have h := sum_le_sum (s := Tᶜ) fun v _ => hin v
    rw [sum_add_distrib,sum_const,smul_eq_mul] at h
    exact h
  have ha : A.card + r = n := card_add_card_compl _
  have hind : ∀ v ∈ T, d v + (2*k+1) + 2*(if v ∈ P then 1 else 0) ≤ k+n+r := by
    intro v hv
    have hv' := mem_compl.mp (ht hv)
    have h₁ := outside (R v) hv' (hloop v) (if v ∈ P then 1 else 0) (by
      split
      · rename_i h
        obtain ⟨w,hw,hne,hm,_⟩ := hmiss v h
        exact .inr ⟨rfl,w,hw,hne,hm⟩
      · exact .inl rfl)
    have h₂ := outside (R · v) hv' (hloop v) (if v ∈ P then 1 else 0) (by
      split
      · rename_i h
        obtain ⟨w,hw,hne,_,hm⟩ := hmiss v h
        exact .inr ⟨rfl,w,hw,hne,hm⟩
      · exact .inl rfl)
    have h₃ := hins v hv'
    have h₄ := hout v
    unfold d r at *
    omega
  have h₂ := sum_le_sum hind
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hp,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h₂
  have h₃ := sum_le_sum (s := univ) fun v _ => hout v
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,card_univ,
    ← balance R] at h₃
  have h₄ := sum_add_sum_compl T d
  change n*k ≤ ∑ v, d v + n at h₃
  have h₅ : Tᶜ.card*k + T.card*(k+n+r) = n*k + T.card*(n+r) := by
    have ht' : T.card + Tᶜ.card = n := card_add_card_compl _
    rw [← ht']
    ring
  change ∑ v ∈ T, d v + T.card*(2*k+1) + 2*P.card ≤ T.card*(k+n+r) at h₂
  omega

/-- Count missed insertions, retaining the gain at each marked vertex on
the cycle and at outside vertices missing a pair of opposite arcs. -/
theorem count (hloop : ∀ x, ¬R x x)
    (hout : ∀ x, k ≤ (univ.filter (R x)).card + 1)
    (hin : ∀ x, (univ.filter (R · x)).card + (if x ∈ B then 1 else 0) ≤ k)
    (hins : ∀ v ∉ A, (A.filter (R · v)).card + (A.filter (R v)).card ≤ A.card)
    (P : Finset X) (hp : P ⊆ Aᶜ)
    (hmiss : ∀ v ∈ P, ∃ w ∉ A, w ≠ v ∧ ¬R v w ∧ ¬R w v) :
    let r := Aᶜ.card
    let n := Fintype.card X
    r*(2*k+1) + (A ∩ B).card + 2*P.card ≤ n + r*(n+r) := by
  have h := count_on (fun v => if v ∈ B then 1 else 0) hloop hout hin hins Aᶜ
    Subset.rfl P hp hmiss
  rw [compl_compl,sum_boole,filter_mem_eq_inter] at h
  exact h

variable [Nonempty X]

/-- If at least k vertices have the stronger indegree bound, the longest
cycle spans when 2n+2 ≤ 3k. -/
theorem spanning_cycle (hk : 2 ≤ k) (hs : 2*Fintype.card X + 2 ≤ 3*k)
    (hloop : ∀ x, ¬R x x)
    (hout : ∀ x, k ≤ (univ.filter (R x)).card + 1)
    (hin : ∀ x, (univ.filter (R · x)).card + (if x ∈ B then 1 else 0) ≤ k)
    (hb : k ≤ B.card) : CycleOn R univ := by
  obtain ⟨A,hc,ha,hins⟩ := longest_cycle hk hloop hout
  suffices h : A = univ by rwa [← h]
  by_contra hn
  have hh := count hloop hout hin hins ∅ (empty_subset _) (by simp)
  simp only [card_empty,mul_zero,add_zero] at hh
  let r := Aᶜ.card
  let n := Fintype.card X
  have hne : 1 ≤ r := card_pos.mpr (nonempty_iff_ne_empty.mpr (by simpa using hn))
  have he : A.card + r = n := card_add_card_compl A
  have hi : B.card ≤ (A ∩ B).card + r := by
    rw [← card_inter_add_card_sdiff B A,inter_comm]
    exact Nat.add_le_add_left (card_le_card (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)) _
  change r*(2*k+1) + (A ∩ B).card ≤ n + r*(n+r) at hh
  change 2*n+2 ≤ 3*k at hs
  have hl : n+r+1 ≤ 2*k := by omega
  zify at hne hl hh hi hb hs
  nlinarith [mul_nonneg (sub_nonneg.mpr hne) (sub_nonneg.mpr hl)]

omit [Nonempty X] [DecidableEq X] [Fintype X] in
private lemma insert_chain {L : List X} {v : X} (hc : L.IsChain R)
    (hs : ∀ x ∈ L, R v x ∨ R x v) :
    ∃ W : List X, W.Perm (v :: L) ∧ W.IsChain R ∧
      ∀ x ∈ W.head?, x = v ∨ x ∈ L.head? := by
  induction L with
  | nil => exact ⟨[v],List.Perm.refl _,by simp⟩
  | cons a L ih =>
    by_cases h : R v a
    · exact ⟨v :: a :: L,List.Perm.refl _,List.isChain_cons_cons.mpr ⟨h,hc⟩,by simp⟩
    have hav := (hs a List.mem_cons_self).resolve_left h
    obtain ⟨W,hw,hc',hh⟩ := ih (List.isChain_cons.mp hc).2
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    refine ⟨a :: W,(hw.cons a).trans (List.Perm.swap _ _ _),List.isChain_cons.mpr
      ⟨?_,hc'⟩,by simp⟩
    intro x hx
    rcases hh x hx with rfl|he
    · exact hav
    · exact (List.isChain_cons.mp hc).1 _ he

omit [Nonempty X] [Fintype X] in
private lemma chain_of_semicomplete (A : Finset X)
    (hs : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → R v w ∨ R w v) :
    ∃ L : List X, L.Nodup ∧ L.IsChain R ∧ L.toFinset = A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert v A hv ih =>
    obtain ⟨L,hn,hc,rfl⟩ := ih (fun x hx y hy => hs x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    obtain ⟨W,hw,hch,_⟩ := insert_chain (v := v) hc (by
      intro x hx
      exact hs _ (mem_insert_self _ _) _ (mem_insert_of_mem (List.mem_toFinset.mpr hx))
        (fun he => hv (List.mem_toFinset.mpr (he.symm ▸ hx))))
    refine ⟨W,hw.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simpa using hv,hn⟩),hch,?_⟩
    rw [← List.toFinset_cons]
    ext y
    exact List.mem_toFinset.trans (hw.mem_iff.trans List.mem_toFinset.symm)

/-- The two-sided bounds force a spanning directed path up to 3n = 4k+1.
A non-adjacent pair off a longest cycle would improve the count by four. -/
theorem spanning_path_or_low (hk : 4 ≤ k)
    (hs : 3*Fintype.card X ≤ 4*k+1 ∨
      (2*Fintype.card X < 3*k ∧ ∃ z, (univ.filter (R · z)).card ≤ 1))
    (hloop : ∀ x, ¬R x x)
    (hout : ∀ x, k ≤ (univ.filter (R x)).card + 1)
    (hin : ∀ x, (univ.filter (R · x)).card ≤ k) :
    ∃ L : List X, L.Nodup ∧ L.IsChain R ∧ ∀ v, v ∈ L := by
  obtain ⟨A,hc,ha,hins⟩ := longest_cycle (by omega : 2 ≤ k) hloop hout
  let n := Fintype.card X
  let r := Aᶜ.card
  have he : A.card + r = n := card_add_card_compl A
  change 3*n ≤ 4*k+1 ∨ (2*n < 3*k ∧ ∃ z, (univ.filter (R · z)).card ≤ 1) at hs
  have hnk : 2*n < 3*k := by omega
  have hsemi : ∀ v ∈ Aᶜ, ∀ w ∈ Aᶜ, v ≠ w → R v w ∨ R w v := by
    intro v hv w hw hne
    by_contra! h
    have hsub : {v,w} ⊆ Aᶜ := insert_subset hv (singleton_subset_iff.mpr hw)
    have hsize := card_le_card hsub
    rw [card_pair hne] at hsize
    change 2 ≤ r at hsize
    have hlow : n+r+1 ≤ 2*k := by omega
    rcases hs with hs|⟨hs,z,hz⟩
    · have hh := count (B := ∅) hloop hout (by simpa using hin) hins {v,w} hsub (by
        intro a ha'
        rcases mem_insert.mp ha' with rfl|hw'
        · exact ⟨w,mem_compl.mp hw,hne.symm,h⟩
        · rw [mem_singleton.mp hw']
          exact ⟨v,mem_compl.mp hv,hne,h.2,h.1⟩)
      simp only [card_pair hne,inter_empty,card_empty,add_zero] at hh
      change r*(2*k+1)+2*2 ≤ n+r*(n+r) at hh
      zify at hh hs hsize hlow
      nlinarith [mul_nonneg (sub_nonneg.mpr hsize) (sub_nonneg.mpr hlow)]
    · let M := fun u => if u = z then k-1 else 0
      have hi : ∀ x, (univ.filter (R · x)).card + M x ≤ k := by
        intro x
        by_cases h : x = z
        · subst x
          simp only [M,ite_true]
          omega
        · simpa [M,h] using hin x
      let T := Aᶜ.erase z
      obtain ⟨a,hat,hmiss⟩ : ∃ a ∈ T, ∃ b ∉ A, b ≠ a ∧ ¬R a b ∧ ¬R b a := by
        by_cases hvz : v = z
        · exact ⟨w,mem_erase.mpr ⟨by rw [← hvz]; exact hne.symm,hw⟩,
            v,mem_compl.mp hv,hne,h.2,h.1⟩
        · exact ⟨v,mem_erase.mpr ⟨hvz,hv⟩,w,mem_compl.mp hw,hne.symm,h⟩
      have hh := count_on M hloop hout hi hins T (erase_subset _ _) {a}
        (singleton_subset_iff.mpr hat) (fun u hu => by rw [mem_singleton.mp hu]; exact hmiss)
      have hm : ∑ v ∈ Tᶜ, M v = k-1 := by
        have hz' : z ∈ Tᶜ := mem_compl.mpr (notMem_erase _ _)
        simp [M,hz']
      rw [hm,card_singleton] at hh
      change T.card*(2*k+1)+(k-1)+2*1 ≤ n + T.card*(n+r) at hh
      have ht : r ≤ T.card+1 := by
        by_cases hza : z ∈ Aᶜ
        · exact (card_erase_add_one hza).symm.le
        · simp [T,r,erase_eq_of_notMem hza]
      zify [show 1 ≤ k by omega] at ht hh hs hsize hlow
      nlinarith [mul_nonneg (sub_nonneg.mpr hsize) (sub_nonneg.mpr hlow),
        mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 2*(k : ℤ)+1-(n+r) by linarith)]
  obtain ⟨L,hn,hch,hmem⟩ := chain_of_semicomplete Aᶜ hsemi
  obtain ⟨a,ha',hjoin⟩ : ∃ a ∈ A, ∀ x ∈ L.getLast?, R x a := by
    by_cases hl : L = []
    · obtain ⟨a,ha'⟩ := card_pos.mp (by omega : 0 < A.card)
      exact ⟨a,ha',by simp [hl]⟩
    let x := L.getLast hl
    by_contra! h
    have hsub : univ.filter (R x) ⊆ Aᶜ := by
      intro v hv
      apply mem_compl.mpr
      intro hva
      obtain ⟨y,hy,hyv⟩ := h v hva
      rw [List.getLast?_eq_some_getLast hl] at hy
      exact hyv ((Option.mem_some_iff.mp hy).symm ▸ (mem_filter.mp hv).2)
    have hsize := card_le_card hsub
    have hx := hout x
    change (univ.filter (R x)).card ≤ r at hsize
    omega
  obtain ⟨V,hnd,hm,hc'⟩ := hc.rotate ha'
  refine ⟨L ++ a :: V,List.nodup_append.mpr ⟨hn,hnd,?_⟩,
    List.isChain_append.mpr ⟨hch,(List.isChain_append.mp hc').1,?_⟩,?_⟩
  · intro u hu v hv huv
    subst v
    exact mem_compl.mp (hmem ▸ List.mem_toFinset.mpr hu) (hm ▸ List.mem_toFinset.mpr hv)
  · simpa using hjoin
  · intro v
    rw [List.mem_append,← List.mem_toFinset,hmem,← List.mem_toFinset,hm,mem_compl]
    exact or_iff_not_imp_left.mpr not_not.mp

theorem spanning_path (hk : 4 ≤ k) (hs : 3*Fintype.card X ≤ 4*k+1)
    (hloop : ∀ x, ¬R x x)
    (hout : ∀ x, k ≤ (univ.filter (R x)).card + 1)
    (hin : ∀ x, (univ.filter (R · x)).card ≤ k) :
    ∃ L : List X, L.Nodup ∧ L.IsChain R ∧ ∀ v, v ∈ L :=
  spanning_path_or_low hk (.inl hs) hloop hout hin

end WOW199.Directed
