/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.SplitTraceable

/-!
# Opening a regular incidence cycle at two specified rows

In a balanced bipartite graph of degree k on each side and part size
strictly below 2k, a Hamiltonian cycle can be forced through a specified
pair of edges at one column. Replacing the other columns by disjoint
paths gives a spanning chain between the two specified rows.
-/

@[expose] public section

namespace WOW199.PrescribedCycle
open Finset SimpleGraph
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Restrict a single column to two neighbors before applying the
bipartite degree sequence theorem. Only k−2 rows lose a neighbor. -/
theorem force {k m : ℕ} (hk : 2 ≤ k) (hm : m < 2*k)
    (hx : Fintype.card X = m) (hy : Fintype.card Y = m)
    (R : X → Y → Prop)
    (hr : ∀ x, (univ.filter (R x)).card = k)
    (hc : ∀ c, (univ.filter fun x => R x c).card = k)
    (e : Y) (a b : X) (hab : a ≠ b) (ha : R a e) (hb : R b e) :
    HasBipHamCycle m (fun x c => R x c ∧ (c = e → x = a ∨ x = b)) := by
  let B := fun x c => R x c ∧ (c = e → x = a ∨ x = b)
  let : DecidableRel B := fun _ _ => Classical.propDecidable _
  let T := ((univ.filter fun x => R x e).erase a).erase b
  have ht : T.card = k-2 := by
    have hua : a ∈ univ.filter (fun x => R x e) := mem_filter.mpr ⟨mem_univ a,ha⟩
    have hub : b ∈ (univ.filter fun x => R x e).erase a := mem_erase.mpr ⟨hab.symm,mem_filter.mpr ⟨mem_univ b,hb⟩⟩
    unfold T
    rw [card_erase_of_mem hub,card_erase_of_mem hua,hc]
    omega
  have hmk : k ≤ m := (hr a).symm.le.trans ((card_le_univ _).trans_eq hy)
  have hrow (x : X) : k ≤ (univ.filter (B x)).card + 1 ∧
      (x ∉ T → k ≤ (univ.filter (B x)).card) := by
    have hsub : univ.filter (R x) ⊆ insert e (univ.filter (B x)) := by
      intro c h
      rcases eq_or_ne c e with rfl | hne
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,
        fun he => (hne he).elim⟩)
    rw [← hr x]
    refine ⟨(card_le_card hsub).trans (card_insert_le _ _),fun hxt => card_le_card ?_⟩
    intro c h
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,?_⟩
    rintro rfl
    by_contra! hn
    exact hxt (mem_erase.mpr ⟨hn.2,mem_erase.mpr ⟨hn.1,mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp h).2⟩⟩⟩)
  have hcol (c : Y) : 2 ≤ (univ.filter fun x => B x c).card ∧
      (c ≠ e → k ≤ (univ.filter fun x => B x c).card) := by
    by_cases he : c = e
    · subst c
      have hsub : {a,b} ⊆ univ.filter fun x => B x e := by
        simp only [insert_subset_iff,singleton_subset_iff,mem_filter,mem_univ,B,ha,hb]
        simp
      exact ⟨(card_pair hab).symm.le.trans (card_le_card hsub),fun h => (h rfl).elim⟩
    · have heq : (univ.filter fun x => B x c) = univ.filter fun x => R x c := by
        ext x; simp [B,he]
      rw [heq,hc]
      exact ⟨hk,fun _ => le_rfl⟩
  apply bipartite_chvatal_hamiltonian (by omega) hx hy B
  intro r q hrl hql hrq h
  obtain ⟨x,hu⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < m-q) h.1)
  obtain ⟨c,hv⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < m-r) h.2)
  have hr1 := (mem_filter.mp hu).2
  have hq1 := (mem_filter.mp hv).2
  have h1 := (hrow x).1.trans (Nat.add_le_add_right hr1 1)
  have h2 := (hcol c).1.trans hq1
  by_cases hq : q < k
  · have hl : m-r ≤ ({e} : Finset Y).card := h.2.trans (card_le_card (by
      intro d hd
      have hh := (mem_filter.mp hd).2
      apply mem_singleton.mpr
      by_contra hne
      exact (not_le.mpr hq) (((hcol d).2 hne).trans hh)))
    rw [card_singleton] at hl
    omega
  have hl : m-q ≤ T.card := h.1.trans (card_le_card (by
    intro v hv'
    have hh := (mem_filter.mp hv').2
    by_contra hn
    have := ((hrow v).2 hn).trans hh
    omega))
  omega

/- Rotate so the column to be opened is last. -/
omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
lemma last_column {m : ℕ} (hm : 0 < m) (R : X → Y → Prop)
    (hh : HasBipHamCycle m R) (e : Y) :
    ∃ (f : Fin m ≃ X) (g : Fin m ≃ Y),
      g ⟨m-1,by omega⟩ = e ∧ IsBipHamCycle R f g := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨f,g,h⟩ := hh
  let t : Fin m := ⟨m-1,by omega⟩
  let u := g.symm e - t
  let p := Equiv.addLeft u
  have hn (i : Fin m) : p (finNext i) = finNext (p i) := by
    change u + finNext i = finNext (u + i)
    apply Fin.ext
    simp only [Fin.val_add,finNext]
    rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
  refine ⟨p.trans f,p.trans g,?_,fun i => ⟨(h (p i)).1,?_⟩⟩
  · change g (g.symm e - t + t) = e
    rw [sub_add_cancel,Equiv.apply_symm_apply]
  · simp only [Equiv.trans_apply,hn]
    exact (h (p i)).2

section Lift
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {S : Finset α}

omit [Fintype Y] [DecidableEq Y] [DecidableEq α] in
private lemma build_prefix {m : ℕ} (hm : 0 < m) (f : Fin m ≃ ↥S) (g : Fin m ≃ Y)
    (D : Y → Finset α)
    (hout : ∀ c, Disjoint (D c) S)
    (hdis : ∀ c d, c ≠ d → Disjoint (D c) (D d))
    (hpass : ∀ i : Fin m, i.val+1 < m →
      ∃ B : List α, ∃ hb : B ≠ [], B.Nodup ∧ B.IsChain G.Adj ∧
        (∀ u, u ∈ B ↔ u ∈ D (g i)) ∧
        G.Adj (f i).1 (B.head hb) ∧ G.Adj (B.getLast hb) (f (finNext i)).1)
    (n : ℕ) (hn : n < m) :
    ∃ L : List α, ∃ hl : L ≠ [], L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ u, u ∈ L ↔ (∃ i : Fin m, i.val ≤ n ∧ u = (f i).1) ∨
        ∃ i : Fin m, i.val < n ∧ u ∈ D (g i)) ∧
      L.head hl = (f ⟨0,hm⟩).1 ∧ L.getLast hl = (f ⟨n,hn⟩).1 := by
  induction n with
  | zero =>
    refine ⟨[(f ⟨0,hm⟩).1],by simp,by simp,by simp,fun u => ?_,rfl,rfl⟩
    simp only [List.mem_singleton,Nat.not_lt_zero,false_and,exists_false,or_false]
    constructor
    · exact fun h => ⟨⟨0,hm⟩,le_rfl,h⟩
    · rintro ⟨i,hi,rfl⟩
      rw [show i = (⟨0,hm⟩ : Fin m) by apply Fin.ext; simp; omega]
  | succ n ih =>
    obtain ⟨L,hl,hln,hlc,hlm,hla,hlb⟩ := ih (by omega)
    let j : Fin m := ⟨n,by omega⟩
    let t : Fin m := ⟨n+1,hn⟩
    obtain ⟨B,hb,hbn,hbc,hbm,hxb,hby⟩ := hpass j hn
    have ht : finNext j = t := Fin.ext (Nat.mod_eq_of_lt hn)
    rw [ht] at hby
    have hdisj : List.Disjoint L B := by
      intro u hu hv
      have hb' := (hbm _).mp hv
      rcases (hlm _).mp hu with ⟨i,_,rfl⟩ | ⟨i,hi,hi'⟩
      · exact disjoint_left.mp (hout _) hb' (f i).2
      · exact disjoint_left.mp (hdis _ _ (fun he =>
          (ne_of_lt (show i < j from hi)) (g.injective he))) hi' hb'
    have hnmem : (f t).1 ∉ L ++ B := by
      intro he
      rcases List.mem_append.mp he with he | he
      · rcases (hlm _).mp he with ⟨i,hi,hf⟩ | ⟨i,_,hi⟩
        · have := congrArg Fin.val (f.injective (Subtype.ext hf))
          unfold t at this; simp only at this; omega
        · exact disjoint_left.mp (hout _) hi (f t).2
      · exact disjoint_left.mp (hout _) ((hbm _).mp he) (f t).2
    have hboth : (L ++ B).IsChain G.Adj := by
      refine List.isChain_append.mpr ⟨hlc,hbc,?_⟩
      simpa [List.getLast?_eq_some_getLast hl,List.head?_eq_some_head hb,hlb,j] using hxb
    have hne : L ++ B ≠ [] := List.append_ne_nil_of_left_ne_nil hl _
    refine ⟨(L ++ B) ++ [(f t).1],by simp,?_,?_,?_,?_,?_⟩
    · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hln,hbn,?_⟩,by simp,?_⟩
      · rintro u hu v hv rfl
        exact hdisj hu hv
      · rintro u hu v hv rfl
        exact hnmem ((List.mem_singleton.mp hv) ▸ hu)
    · refine List.isChain_append.mpr ⟨hboth,by simp,?_⟩
      simpa [List.getLast?_eq_some_getLast hne,List.getLast_append_of_ne_nil _ hb] using hby
    · intro u
      simp only [List.mem_append,hlm,hbm,List.mem_singleton]
      constructor
      · rintro (((⟨i,h,e⟩ | ⟨i,h,e⟩) | h) | h)
        · exact .inl ⟨i,by omega,e⟩
        · exact .inr ⟨i,by omega,e⟩
        · exact .inr ⟨j,by simp [j],h⟩
        · exact .inl ⟨t,le_rfl,h⟩
      · rintro (⟨i,h,e⟩ | ⟨i,h,e⟩)
        · by_cases hi : i.val ≤ n
          · exact .inl (.inl (.inl ⟨i,hi,e⟩))
          · exact .inr ((show i = t by apply Fin.ext; simp [t]; omega) ▸ e)
        · by_cases hi : i.val < n
          · exact .inl (.inl (.inr ⟨i,hi,e⟩))
          · exact .inl (.inr ((show i = j by apply Fin.ext; simp [j]; omega) ▸ e))
    · rw [List.head_append_of_ne_nil hne,List.head_append_of_ne_nil hl,hla]
    · rw [List.getLast_append_of_ne_nil _ (by simp)]
      rfl

/-- Open the prescribed column and replace every remaining column
by a spanning chain joining its two incident rows. -/
lemma lift {k : ℕ} (hk : 2 ≤ k) (hm : S.card < 2*k)
    (hy : Fintype.card Y = S.card) (R : ↥S → Y → Prop)
    (hr : ∀ x, (univ.filter (R x)).card = k)
    (hc : ∀ c, (univ.filter fun x => R x c).card = k)
    (e : Y) (a b : ↥S) (hab : a ≠ b) (ha : R a e) (hb : R b e)
    (D : Y → Finset α) (hout : ∀ c, Disjoint (D c) S)
    (hdis : ∀ c d, c ≠ d → Disjoint (D c) (D d))
    (hpass : ∀ c, c ≠ e → ∀ x y : ↥S, R x c → R y c → x ≠ y →
      ∃ B : List α, ∃ hb : B ≠ [], B.Nodup ∧ B.IsChain G.Adj ∧
        (∀ u, u ∈ B ↔ u ∈ D c) ∧ G.Adj x.1 (B.head hb) ∧ G.Adj (B.getLast hb) y.1) :
    ∃ L : List α, ∃ hl : L ≠ [], L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ u, u ∈ L ↔ u ∈ S ∨ ∃ c, c ≠ e ∧ u ∈ D c) ∧
      L.head hl = a.1 ∧ L.getLast hl = b.1 := by
  have hs : k ≤ S.card := (hr a).symm.le.trans ((card_le_univ _).trans_eq hy)
  have hs' : 0 < S.card := by omega
  obtain ⟨f,g,he,hcy⟩ := last_column hs' _
    (force hk hm (Fintype.card_coe _) hy R hr hc e a b hab ha hb) e
  let last : Fin S.card := ⟨S.card-1,by omega⟩
  let start : Fin S.card := ⟨0,hs'⟩
  have hn : finNext last = start := by
    apply Fin.ext
    simp [finNext,last,start,Nat.sub_add_cancel hs']
  have hne : f last ≠ f start := fun h => by
    have := congrArg Fin.val (f.injective h); simp [last,start] at this; omega
  have hl := (hcy last).1.2 he
  have hf := (hcy last).2.2 he
  rw [hn] at hf
  have hp (i : Fin S.card) (hi : i.val+1 < S.card) :=
    hpass (g i) (fun h => (ne_of_lt (show i < last by
      change i.val < S.card-1; omega)) (g.injective (h.trans he.symm)))
      _ _ (hcy i).1.1 (hcy i).2.1 (fun h => by
        have := congrArg Fin.val (f.injective h)
        simp [finNext,Nat.mod_eq_of_lt hi] at this)
  obtain ⟨L,hL,hd,hch,hmem,hfirst,hlast⟩ :=
    build_prefix hs' f g D hout hdis hp (S.card-1) (by omega)
  change L.head hL = (f start).1 at hfirst
  change L.getLast hL = (f last).1 at hlast
  have hcov (u : α) : u ∈ L ↔ u ∈ S ∨ ∃ c, c ≠ e ∧ u ∈ D c := by
    rw [hmem]
    constructor
    · rintro (⟨i,_,rfl⟩ | ⟨i,hi,hu⟩)
      · exact .inl (f i).2
      · exact .inr ⟨g i,fun h => (ne_of_lt (show i < last from hi))
          (g.injective (h.trans he.symm)),hu⟩
    · rintro (hu | ⟨c,hc',hu⟩)
      · exact .inl ⟨f.symm ⟨u,hu⟩,by omega,by simp⟩
      · obtain ⟨i,rfl⟩ := g.surjective c
        have hne' : i.val ≠ S.card-1 := fun h =>
          hc' ((congrArg g (show i = last from Fin.ext h)).trans he)
        exact .inr ⟨i,by omega,hu⟩
  rcases hf with hf | hf <;> rcases hl with hl | hl
  · exact (hne (hl.trans hf.symm)).elim
  · exact ⟨L,hL,hd,hch,hcov,hfirst.trans (congrArg Subtype.val hf),
      hlast.trans (congrArg Subtype.val hl)⟩
  · refine ⟨L.reverse,by simpa using hL,List.nodup_reverse.mpr hd,
      List.isChain_reverse.mpr (hch.imp fun _ _ h => h.symm),
      fun u => List.mem_reverse.trans (hcov u),?_,?_⟩
    · rw [List.head_reverse,hlast,hl]
    · rw [List.getLast_reverse,hfirst,hf]
  · exact (hne (hl.trans hf.symm)).elim

end Lift
end WOW199.PrescribedCycle
