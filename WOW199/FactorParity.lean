/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import WOW199.FactorGadget

/-!
# Parity count for the 2-factor matching gadget

For each label, internal darts cancel in reverse pairs. The two copies at
a vertex of U also cancel. Of the remaining vertices of the label, the darts
from its U-vertices into T can be grouped into pairs. Summing yields the
required inequality on the number of odd classes.
-/

@[expose] public section
namespace WOW199.Factor
open SimpleGraph Finset

variable {α ι : Type*} [DecidableEq α] {G : SimpleGraph α}

private lemma even_darts (P : Finset G.Dart) (h : ∀ d ∈ P, d.symm ∈ P) : Even P.card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hp : P = ∅
    · simp [hp]
    obtain ⟨d,hd⟩ := nonempty_iff_ne_empty.mpr hp
    have hs := mem_erase.mpr ⟨d.symm_ne,h d hd⟩
    have hl := ih ((P.erase d).erase d.symm)
      (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hd)) (by
        intro x hx
        obtain ⟨hx1,hx2⟩ := mem_erase.mp hx
        obtain ⟨hx3,hx4⟩ := mem_erase.mp hx2
        exact mem_erase.mpr ⟨fun he => hx3 (Dart.symm_involutive.injective he),
          mem_erase.mpr ⟨fun he => hx1 (by rw [← he,Dart.symm_symm]),h x hx4⟩⟩)
    obtain ⟨n,hn⟩ := hl
    exact ⟨n+1,by have := card_erase_add_one hd; have := card_erase_add_one hs; omega⟩

variable [Fintype α] [DecidableRel G.Adj]

/-- Group darts from D into V ∖ S by their initial vertex. -/
theorem crossing (G : SimpleGraph α) [DecidableRel G.Adj] (S D : Finset α) :
    (univ.filter fun d : G.Dart => d.fst ∈ D ∧ d.snd ∉ S).card =
      ∑ v ∈ D, ((univ \ S).filter (G.Adj v)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun d : G.Dart => d.fst)
    (fun _ h => (mem_filter.mp h).2.1 : Set.MapsTo (fun d : G.Dart => d.fst)
      ↑(univ.filter fun d : G.Dart => d.fst ∈ D ∧ d.snd ∉ S) ↑D)]
  apply sum_congr rfl
  intro v hv
  apply card_bij (fun d _ => d.snd)
  · intro d hd
    obtain ⟨hd',he⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hd').2.2⟩,he ▸ d.adj⟩
  · intro d hd e he h
    exact Dart.ext _ _ (Prod.ext ((mem_filter.mp hd).2.trans (mem_filter.mp he).2.symm) h)
  · intro w hw
    obtain ⟨hw',ha⟩ := mem_filter.mp hw
    exact ⟨⟨(v,w),ha⟩,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,hv,(mem_sdiff.mp hw').2⟩,rfl⟩,rfl⟩

private lemma internal (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    (univ.filter fun d : G.Dart => d.fst ∉ S ∧ d.snd ∉ S).card =
      2 * (G.induce ((S : Set α)ᶜ)).edgeSet.ncard := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  have he : Fintype.card H.Dart = 2 * H.edgeSet.ncard := by
    rw [dart_card_eq_twice_card_edges,edgeFinset_card]
    change _ = 2 * Nat.card H.edgeSet
    rw [Nat.card_eq_fintype_card]
  symm
  apply he.symm.trans
  rw [← card_univ]
  apply card_bij (fun d _ => (⟨(d.fst.1,d.snd.1),d.adj⟩ : G.Dart))
  · exact fun d _ => mem_filter.mpr ⟨mem_univ _,d.fst.2,d.snd.2⟩
  · intro d _ e _ h
    exact Dart.ext _ _ (Prod.ext (Subtype.ext (congrArg (fun d : G.Dart => d.fst) h))
      (Subtype.ext (congrArg (fun d : G.Dart => d.snd) h)))
  · intro d hd
    obtain ⟨h1,h2⟩ := (mem_filter.mp hd).2
    exact ⟨⟨(⟨d.fst,h1⟩,⟨d.snd,h2⟩),d.adj⟩,mem_univ _,rfl⟩

variable [Fintype ι] [DecidableEq ι] {f : Nodes G → Option ι} {S U : Finset α} {g : α → ι}

omit [DecidableEq α] [Fintype ι] in
private lemma decompose (f : Nodes G → Option ι) (i : Option ι) :
    count f i = (∑ v, (∑ b, if f (.inl (v,b)) = i then 1 else 0)) +
      (univ.filter fun d : G.Dart => f (.inr d) = i).card := by
  rw [count,Fintype.sum_sum_type,Fintype.sum_prod_type,card_filter]

omit [Fintype ι] in
private lemma missing (h : Pattern G f S U g) :
    count f none = 2*(S \ U).card + 2*(G.induce ((S : Set α)ᶜ)).edgeSet.ncard +
      (univ.filter fun d : G.Dart => d.fst ∈ S ∧ d.snd ∉ S).card := by
  let P := univ.filter fun d : G.Dart => d.fst ∉ S
  have hpair : (P.filter fun d => d.snd ∈ S).card =
      (univ.filter fun d : G.Dart => d.fst ∈ S ∧ d.snd ∉ S).card := by
    apply card_bij (fun d _ => d.symm)
    · intro d hd
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hd).2,(mem_filter.mp (mem_filter.mp hd).1).2⟩
    · exact fun _ _ _ _ he => Dart.symm_involutive.injective he
    · intro d hd
      obtain ⟨h1,h2⟩ := (mem_filter.mp hd).2
      exact ⟨d.symm,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h2⟩,h1⟩,d.symm_symm⟩
  have hc : (P.filter fun d => d.snd ∉ S).card =
      2*(G.induce ((S : Set α)ᶜ)).edgeSet.ncard := by
    unfold P
    rw [filter_filter,internal]
  have hl := card_filter_add_card_filter_not (s := P) (fun d => d.snd ∈ S)
  rw [hpair,hc] at hl
  have hcp : (∑ v, (∑ b, if f (.inl (v,b)) = none then 1 else 0 : ℕ)) = 2*(S \ U).card := by
    simp only [Fintype.sum_bool]
    simp only [h.copies,sum_add_distrib,sum_boole,filter_mem_eq_inter,
      univ_inter,Nat.cast_id,two_mul]
  have hdp : (univ.filter fun d : G.Dart => f (.inr d) = none) = P := by
    ext d; simp [P,h.darts]
  rw [decompose,hcp,hdp]
  omega

private lemma odd_bound (h : Pattern G f S U g) (ha : Bad (gadget G) f) (i : ι) :
    let T := univ \ S
    let X := U.filter fun v => g v = i
    count f (some i) % 2 + 2*((∑ v ∈ X, (T.filter (G.Adj v)).card)/2) ≤
      (∑ v ∈ T, ∑ b, if f (.inl (v,b)) = some i then 1 else 0) +
      (univ.filter fun d : G.Dart => f (.inr d) = some i ∧ d.snd ∉ S).card := by
  intro T X
  let N := univ.filter fun d : G.Dart => f (.inr d) = some i
  let L := N.filter fun d => d.snd ∈ S
  let R := N.filter fun d => d.snd ∉ S
  let c (v) := ∑ b, if f (.inl (v,b)) = some i then 1 else 0
  have hl : Even L.card := by
    apply even_darts
    intro d hd
    obtain ⟨hd',hs⟩ := mem_filter.mp hd
    have he := (mem_filter.mp hd').2
    have hn : d.fst ∈ S := Classical.byContradiction fun hh =>
      by cases (((h.darts d).mpr hh).symm.trans he)
    have he' : f (.inr d.symm) = some i := by
      have hh := ha.agree _ _ (show (gadget G).Adj (.inr d) (.inr d.symm) from rfl)
      rw [he] at hh
      exact ((hh.resolve_left (by simp)).resolve_left
        (fun ht => (h.darts d.symm).mp ht hs)).symm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he'⟩,hn⟩
  have hsplit : L.card + R.card = N.card :=
    card_filter_add_card_filter_not (fun d : G.Dart => d.snd ∈ S)
  have hr : (∑ v ∈ X, (T.filter (G.Adj v)).card) ≤ R.card := by
    unfold T
    rw [← crossing]
    apply card_le_card
    intro d hd
    obtain ⟨hx,hnd⟩ := (mem_filter.mp hd).2
    obtain ⟨hu,hg⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(h.colorD d hu).trans (congrArg some hg)⟩,hnd⟩
  have hev : (∑ v ∈ S, c v) = 2*X.card := by
    have he : ∀ v ∈ S, c v = 2*(if v ∈ X then 1 else 0) := by
      intro v hv
      by_cases hu : v ∈ U
      · by_cases hh : g v = i <;> simp [c,h.color v hu,X,hu,hh]
      · have hn : ∀ b, f (.inl (v,b)) = none := fun b => (h.copies v b).mpr (mem_sdiff.mpr ⟨hv,hu⟩)
        simp [c,hn,X,hu]
    rw [sum_congr rfl he,← mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter,
      inter_eq_right.mpr ((filter_subset _ _).trans h.sub)]
  have he : count f (some i) = (∑ v ∈ T, c v) + 2*X.card + N.card := by
    rw [decompose,← hev]
    exact congrArg (· + N.card) (sum_sdiff (f := c) (subset_univ S)).symm
  rw [show (univ.filter fun d : G.Dart => f (.inr d) = some i ∧ d.snd ∉ S) = R from
    (filter_filter _ _ _).symm]
  change _ ≤ (∑ v ∈ T, c v) + R.card
  obtain ⟨n,hn⟩ := hl
  omega

/-- The deletion count and the odd-class count contradict the factor
inequality on S and on the parts of U carrying a common label. -/
theorem parity_contradiction (h : Pattern G f S U g) (ha : Bad (gadget G) f)
    (hc : (univ \ S).card ≤ (G.induce ((S : Set α)ᶜ)).edgeSet.ncard + (S \ U).card +
      ∑ i, (∑ v ∈ U with g v = i, ((univ \ S).filter (G.Adj v)).card) / 2) : False := by
  let T := univ \ S
  let R := univ.filter fun d : G.Dart => d.fst ∈ S ∧ d.snd ∉ S
  have hcopy : (∑ i, (∑ v ∈ T, ∑ b, if f (.inl (v,b)) = some i then 1 else 0 : ℕ)) ≤
      2*T.card := by
    rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v _
    rw [sum_comm]
    have hh : ∀ b ∈ (univ : Finset Bool),
        (∑ i, if f (.inl (v,b)) = some i then 1 else 0 : ℕ) ≤ 1 := by
      intro b _
      cases f (.inl (v,b)) <;> simp
    simpa using sum_le_sum hh
  have hd : (∑ i, (univ.filter fun d : G.Dart => f (.inr d) = some i ∧ d.snd ∉ S).card) ≤
      R.card := by
    simp only [card_filter]
    rw [sum_comm]
    unfold R
    rw [card_filter]
    apply sum_le_sum
    intro d _
    by_cases hs : d.snd ∈ S
    · simp [hs]
    by_cases hf : d.fst ∈ S
    · simp only [hf,hs,not_false_eq_true,and_true,↓reduceIte]
      cases f (.inr d) <;> simp
    · simp [(h.darts d).mpr hf]
  have hsum := sum_le_sum (s := univ) (fun i _ => odd_bound h ha i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hsum
  have hlt := ha.deficit
  rw [missing h] at hlt
  unfold R at hd
  unfold T at hcopy
  omega

end WOW199.Factor
