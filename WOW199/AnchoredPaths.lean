/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Hall.Finite
public import WOW199.Defs

/-!
# Covering vertices from a maximum independent set

Remove maximal paths one by one. Their first vertices form an independent
set, so Hall's theorem assigns distinct neighbors in any disjoint maximum
independent set. Unused anchors give singleton paths.
-/

@[expose] public section
namespace WOW199
open Finset SimpleGraph

namespace AnchoredPaths
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

/-- Disjoint paths covering W, one starting at each point of A. -/
structure From (G : SimpleGraph α) (A W : Finset α) (t : α → List α) : Prop where
  simple : ∀ a ∈ A, (a :: t a).Nodup
  chain : ∀ a ∈ A, (a :: t a).IsChain G.Adj
  unique : ∀ a ∈ A, ∀ b ∈ A, ∀ v, v ∈ a :: t a → v ∈ b :: t b → a = b
  cover : ∀ v, v ∈ W ↔ ∃ a ∈ A, v ∈ a :: t a

variable {A W I : Finset α} {t : α → List α}
omit [DecidableEq α] in
lemma From.mem (h : From G A W t) {a v : α} (ha : a ∈ A) (hv : v ∈ a :: t a) :
    v ∈ W := (h.cover v).mpr ⟨a,ha,hv⟩

private lemma maximal_path (G : SimpleGraph α) (hne : W.Nonempty) :
    ∃ (a : α) (p : List α), (a :: p).Nodup ∧ (a :: p).IsChain G.Adj ∧
      (∀ x ∈ a :: p, x ∈ W) ∧ (∀ x ∈ W, G.Adj a x → x ∈ a :: p) := by
  classical
  obtain ⟨z,hz⟩ := hne
  have hne : W.Nonempty := ⟨z,hz⟩
  let P := fun n => ∃ q : List α, q.length = n ∧ q.Nodup ∧ q.IsChain G.Adj ∧ ∀ x ∈ q, x ∈ W
  have h1 : P 1 := ⟨[z],rfl,List.nodup_singleton _,List.isChain_singleton _,
    fun x hx => List.mem_singleton.mp hx ▸ hz⟩
  obtain ⟨q,hq,hn,hc,hm⟩ := Nat.findGreatest_spec (card_pos.mpr hne) h1
  have hpos := Nat.le_findGreatest (card_pos.mpr hne) h1
  cases q with
  | nil => simp at hq; omega
  | cons a p =>
    refine ⟨a,p,hn,hc,hm,?_⟩
    intro x hx he
    by_contra hnot
    have hnd := List.nodup_cons.mpr ⟨hnot,hn⟩
    have hsub : (x :: a :: p).toFinset ⊆ W := by
      intro v hv
      rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl | h
      · exact hx
      · exact hm v h
    have hb := card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at hb
    have hle := Nat.le_findGreatest (P := P) hb
      ⟨_,rfl,hnd,List.isChain_cons_cons.mpr ⟨he.symm,hc⟩,
        fun v hv => hsub (List.mem_toFinset.mpr hv)⟩
    simp only [List.length_cons] at hle hq
    omega

/-- Greedy path removal suffices for independent initial vertices. -/
theorem independent_heads (G : SimpleGraph α) (W : Finset α) :
    ∃ A : Finset α, ∃ t : α → List α, G.IsIndepSet (A : Set α) ∧ From G A W t := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hne
    · refine ⟨∅,fun _ => [],?_,?_⟩
      · intro v hv; simp at hv
      · constructor <;> simp
    obtain ⟨a,p,hn,hc,hm,hmax⟩ := maximal_path G hne
    let D := (a :: p).toFinset
    have ha : a ∈ D := List.mem_toFinset.mpr (List.mem_cons_self ..)
    have haw := hm _ (List.mem_cons_self ..)
    have hs : W \ D ⊂ W := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h haw)).2 ha⟩
    obtain ⟨A,t,hind,h⟩ := ih _ hs
    have hb (b) (hba : b ∈ A) := mem_sdiff.mp (h.mem hba (List.mem_cons_self ..))
    have hnedge (b) (hba : b ∈ A) : ¬ G.Adj a b :=
      fun e => (hb b hba).2 (List.mem_toFinset.mpr (hmax b (hb b hba).1 e))
    let u := fun v : α => if v = a then p else t v
    have hu (v) (hv : v ∈ A) : u v = t v :=
      ite_eq_right fun (e : v = a) => (hb v hv).2 (e ▸ ha)
    have hua : u a = p := ite_eq_left rfl
    refine ⟨insert a A,u,?_,?_,?_,?_,?_⟩
    · intro x hx y hy hne hxy
      rcases mem_insert.mp hx with rfl | hxa <;> rcases mem_insert.mp hy with rfl | hya
      · exact hne rfl
      · exact hnedge _ hya hxy
      · exact hnedge _ hxa hxy.symm
      · exact hind hxa hya hne hxy
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rwa [hua]
      · rw [hu x hx]; exact h.simple x hx
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rwa [hua]
      · rw [hu x hx]; exact h.chain x hx
    · intro x hx y hy v hvx hvy
      rcases mem_insert.mp hx with rfl | hxA <;> rcases mem_insert.mp hy with rfl | hyA
      · rfl
      · rw [hua] at hvx
        rw [hu _ hyA] at hvy
        exact ((mem_sdiff.mp (h.mem hyA hvy)).2 (List.mem_toFinset.mpr hvx)).elim
      · rw [hua] at hvy
        rw [hu _ hxA] at hvx
        exact ((mem_sdiff.mp (h.mem hxA hvx)).2 (List.mem_toFinset.mpr hvy)).elim
      · rw [hu _ hxA] at hvx
        rw [hu _ hyA] at hvy
        exact h.unique _ hxA _ hyA _ hvx hvy
    · intro v
      constructor
      · intro hv
        by_cases hd : v ∈ D
        · exact ⟨a,mem_insert_self ..,by rw [hua]; exact List.mem_toFinset.mp hd⟩
        obtain ⟨x,hx,hvx⟩ := (h.cover v).mp (mem_sdiff.mpr ⟨hv,hd⟩)
        exact ⟨x,mem_insert_of_mem hx,by rwa [hu _ hx]⟩
      · rintro ⟨x,hx,hvx⟩
        rcases mem_insert.mp hx with rfl | hx
        · rw [hua] at hvx; exact hm _ hvx
        · rw [hu _ hx] at hvx; exact (mem_sdiff.mp (h.mem hx hvx)).1

/-- Replacing neighbors of a set of heads by the heads cannot increase
the size of a maximum independent set. -/
private lemma match_heads (hi : G.IsIndepSet (I : Set α))
    (hmax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (ha : G.IsIndepSet (A : Set α)) (hd : Disjoint A I) :
    ∃ f : ↥A → α, Function.Injective f ∧ ∀ a, f a ∈ I ∧ G.Adj (f a) a.1 := by
  classical
  let M := fun a : ↥A => I.filter fun v => G.Adj v a.1
  suffices ∀ U : Finset ↥A, U.card ≤ (U.biUnion M).card by
    obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp this
    exact ⟨f,hf,fun a => mem_filter.mp (hm a)⟩
  intro U
  let T := U.image Subtype.val
  let N := U.biUnion M
  have ht : T ⊆ A := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact a.2
  have hn : N ⊆ I := by
    intro x hx
    obtain ⟨a,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have hna (x) (hx : x ∈ T) (y) (hy : y ∈ I \ N) (e : G.Adj y x) : False := by
    obtain ⟨a,hu,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨a,hu,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,e⟩⟩)
  have hle := hmax (T ∪ (I \ N)) (by
    intro x hx y hy hne e
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact ha (ht hx) (ht hy) hne e
    · exact hna _ hx _ hy e.symm
    · exact hna _ hy _ hx e
    · exact hi (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hne e)
  rw [card_union_of_disjoint (hd.mono ht sdiff_subset),card_sdiff_of_subset hn,
    show T.card = U.card from card_image_of_injective _ Subtype.val_injective] at hle
  change U.card ≤ N.card
  have := card_le_card hn
  omega

/-- Cover I ∪ W by paths rooted at the points of I. -/
theorem anchored_cover (hi : G.IsIndepSet (I : Set α))
    (hmax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hd : Disjoint W I) :
    ∃ t, From G I (I ∪ W) t := by
  classical
  obtain ⟨A,t,ha,h⟩ := independent_heads G W
  have hsub : A ⊆ W := fun a hA => h.mem hA (List.mem_cons_self ..)
  obtain ⟨f,hf,hm⟩ := match_heads hi hmax ha (hd.mono_left hsub)
  let u (v : α) := if hv : ∃ a, f a = v then hv.choose.1 :: t hv.choose.1 else []
  have huf (a : ↥A) : u (f a) = a.1 :: t a.1 := by
    unfold u
    have he : ∃ b, f b = f a := ⟨a,rfl⟩
    rw [dite_eq_left he,hf he.choose_spec]
  have hu (x v) (hv : v ∈ u x) : ∃ a : ↥A, f a = x ∧ v ∈ a.1 :: t a.1 := by
    by_cases he : ∃ a, f a = x
    · obtain ⟨a,rfl⟩ := he
      rw [huf] at hv
      exact ⟨a,rfl,hv⟩
    · simp only [u,dite_eq_right he,List.not_mem_nil] at hv
  have hw (x v) (hv : v ∈ u x) : v ∈ W := by
    obtain ⟨a,_,hva⟩ := hu x v hv
    exact h.mem a.2 hva
  refine ⟨u,?_,?_,?_,?_⟩
  · intro x hx
    apply List.nodup_cons.mpr
    refine ⟨fun he => disjoint_left.mp hd (hw _ _ he) hx,?_⟩
    by_cases he : ∃ a, f a = x
    · obtain ⟨a,rfl⟩ := he
      rw [huf]
      exact h.simple _ a.2
    · rw [show u x = [] from dite_eq_right he]; simp
  · intro x _
    by_cases he : ∃ a, f a = x
    · obtain ⟨a,rfl⟩ := he
      rw [huf]
      exact List.isChain_cons_cons.mpr ⟨(hm a).2,h.chain _ a.2⟩
    · rw [show u x = [] from dite_eq_right he]; simp
  · intro x hx y hy v hvx hvy
    rcases List.mem_cons.mp hvx with rfl | hvx <;> rcases List.mem_cons.mp hvy with hvy | hvy
    · exact hvy
    · exact (disjoint_left.mp hd (hw _ _ hvy) hx).elim
    · exact (disjoint_left.mp hd (hw _ _ hvx) (hvy ▸ hy)).elim
    · obtain ⟨a,rfl,hva⟩ := hu _ _ hvx
      obtain ⟨b,rfl,hvb⟩ := hu _ _ hvy
      exact congrArg f (Subtype.ext (h.unique _ a.2 _ b.2 _ hva hvb))
  · intro v
    constructor
    · intro hv
      rcases mem_union.mp hv with hv | hv
      · exact ⟨v,hv,List.mem_cons_self ..⟩
      · obtain ⟨a,hA,hv⟩ := (h.cover _).mp hv
        let z : ↥A := ⟨a,hA⟩
        exact ⟨f z,(hm z).1,List.mem_cons_of_mem _ (by rw [huf]; exact hv)⟩
    · rintro ⟨x,hx,hv⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact mem_union_left _ hx
      · exact mem_union_right _ (hw _ _ hv)

end AnchoredPaths
end WOW199
