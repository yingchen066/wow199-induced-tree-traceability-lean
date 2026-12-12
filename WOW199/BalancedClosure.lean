/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.JoinBound
public import WOW199.MinimumCut
public import WOW199.ApexBridge

/-!
# Closing the cross edges of a balanced independent set

Keep one side independent throughout a maximal nontraceable extension.
An original row of degree κ cannot stay incomplete at part size 2κ:
a row of degree κ+1 would meet it in exactly one column. The remaining
low rows are controlled by strict expansion.
-/

@[expose] public section
namespace WOW199.BalancedClosure
open SimpleGraph Finset Apex IndependentClosure
open scoped Classical

variable {α : Type*} [DecidableEq α] {G D : SimpleGraph α}
  {I S L : Finset α} {k : ℕ}

omit [DecidableEq α] in
lemma mono (h : G ≤ D) (A : Finset α) (x : α) : N G A x ⊆ N D A x :=
  fun _ hy => mem_N.mpr ⟨(mem_N.mp hy).1,h (mem_N.mp hy).2⟩

variable [Fintype α] [Nontrivial α]

/- A second row meeting a full star in precisely one leaf has
no other leaf in the independent set. -/
omit [Nontrivial α] in
lemma overlap (ht : largestInducedTreeSize G ≤ k+2) (hi : G.IsIndepSet (I : Set α))
    {x z : α} (hx : x ∉ I) (hz : z ∉ I)
    (hfull : (N G I z).card = k+1) (hlarge : 2 ≤ (N G I x).card) :
    (N G I x ∩ N G I z).card ≠ 1 := by
  intro he
  obtain ⟨a,ha⟩ := card_eq_one.mp he
  have hab := mem_inter.mp (ha.symm ▸ mem_singleton_self a : a ∈ N G I x ∩ N G I z)
  have hne : x ≠ z := by
    rintro rfl
    rw [inter_self] at he
    omega
  have hstar := isTree_induce_star z (N G I z) (fun _ h => (mem_N.mp h).2)
    (hi.mono (sub G I z))
  by_cases had : G.Adj z x
  · let P := N G I z \ N G I x
    let Q := N G I x \ N G I z
    have hp : P ⊆ I := sdiff_subset.trans (sub _ _ _)
    have hq : Q ⊆ I := sdiff_subset.trans (sub _ _ _)
    have ht' := isTree_induce_doubleStar had P Q (fun h => hz (hp h)) (fun h => hx (hp h))
      (fun h => hz (hq h)) (fun h => hx (hq h))
      (fun _ h => (mem_N.mp (mem_sdiff.mp h).1).2)
      (fun _ h e => (mem_sdiff.mp h).2 (mem_N.mpr ⟨hp h,e⟩))
      (fun _ h => (mem_N.mp (mem_sdiff.mp h).1).2)
      (fun _ h e => (mem_sdiff.mp h).2 (mem_N.mpr ⟨hq h,e⟩))
      (hi.mono (union_subset hp hq))
    have hle := (card_le_largestInducedTreeSize ht').trans ht
    have hd : Disjoint P Q := sdiff_disjoint.mono_right sdiff_subset
    have hw : P ∪ Q ⊆ I := union_subset hp hq
    rw [card_insert_of_notMem (by simp [had.ne,show z ∉ P ∪ Q from fun h => hz (hw h)]),
      card_insert_of_notMem (fun h => hx (hw h)),card_union_of_disjoint hd] at hle
    have h1 := card_sdiff_add_card_inter (N G I x) (N G I z)
    have h2 := card_sdiff_add_card_inter (N G I z) (N G I x)
    rw [inter_comm] at h2
    unfold P Q at hle
    omega
  · have hnx : x ∉ insert z (N G I z) := fun h =>
      (mem_insert.mp h).elim hne fun h' => hx (sub _ _ _ h')
    have ht' := isTree_induce_insert_of_unique_adj hstar hnx
      (mem_insert_of_mem hab.2) (mem_N.mp hab.1).2 (by
        intro u hu e
        rcases mem_insert.mp hu with rfl | hu
        · exact (had e.symm).elim
        exact mem_singleton.mp (ha ▸ mem_inter.mpr
          ⟨mem_N.mpr ⟨sub _ _ _ hu,e⟩,hu⟩))
    have := (card_le_largestInducedTreeSize ht').trans ht
    rw [card_insert_of_notMem hnx,card_insert_of_notMem (fun h => hz (sub _ _ _ h))] at this
    omega

/- Removing the complement of an independent set leaves one component
per point, and the incidence degree is at most the cross degree. -/
omit [Nontrivial α] in
lemma isolated (hi : G.IsIndepSet (I : Set α)) (hd : Disjoint I S) (hu : I ∪ S = univ) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = I.card ∧
    ∀ x, (compNbhd G S x).card ≤ (N G I x).card := by
  let H := G.induce ((S : Set α)ᶜ)
  have hI (v : ↥((S : Set α)ᶜ)) : v.1 ∈ I :=
    (mem_union.mp (hu.symm ▸ mem_univ v.1 : v.1 ∈ I ∪ S)).resolve_right v.2
  have hin : Function.Injective H.connectedComponentMk := by
    intro u v he
    obtain ⟨p⟩ := ConnectedComponent.exact he
    cases p with
    | nil => rfl
    | @cons _ w _ e _ => exact (hi (hI u) (hI w) (G.ne_of_adj e) e).elim
  let f : ↥I → H.ConnectedComponent := fun u =>
    H.connectedComponentMk ⟨u.1,Finset.disjoint_left.mp hd u.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (congrArg (fun v : ↥((S : Set α)ᶜ) => v.1) (hin h)),fun c => ?_⟩
    obtain ⟨v,h⟩ := Quot.exists_rep c
    exact ⟨⟨v.1,hI v⟩,h⟩
  refine ⟨(Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (by simp),fun x => ?_⟩
  apply card_le_card_of_injOn (fun c => (Quot.exists_rep (show H.ConnectedComponent from c)).choose.1)
  · intro c hc
    obtain ⟨v,hv,e⟩ := mem_compNbhd.mp hc
    have eq : (Quot.exists_rep c).choose = v := hin ((Quot.exists_rep c).choose_spec.trans hv.symm)
    exact mem_N.mpr ⟨hI _,(congrArg (fun w : ↥((S : Set α)ᶜ) => G.Adj x w.1) eq).mpr e⟩
  · intro c _ d _ h
    have he : (Quot.exists_rep c).choose = (Quot.exists_rep d).choose := Subtype.ext h
    rw [← (Quot.exists_rep c).choose_spec,← (Quot.exists_rep d).choose_spec,he]

/-- The degree-sum rule is needed only for missing cross edges. All
incidence constraints involving the tree bound are on the original graph. -/
structure Data (G D : SimpleGraph α) (I S L : Finset α) (k : ℕ) : Prop where
  pos : 4 ≤ k
  bal : I.card = S.card
  size : S.card ≤ 2*k
  sub : L ⊆ S
  many : 2 ≤ L.card
  graph : G ≤ D
  upper : ∀ x ∈ S, (N G I x).card ≤ k+1
  lower : ∀ v ∈ I, k ≤ (N G S v).card
  full : S.card = 2*k → ∃ x ∈ S, (N G I x).card = k+1
  meet : ∀ x ∈ S, ∀ z ∈ S, (N G I z).card = k+1 →
    2 ≤ (N G I x).card → (N G I x ∩ N G I z).card ≠ 1
  miss : ∀ x ∈ L, ∃ v ∈ I, ¬ D.Adj x v
  high : ∀ x ∈ S \ L, ∀ v ∈ I, D.Adj x v
  closed : ∀ x ∈ S, ∀ v ∈ I, ¬ D.Adj x v →
    (N D I x).card + (N D S v).card ≤ S.card
  expand : ∀ T ⊆ I, (∀ x ∈ L, N G I x ⊆ T) → L.card < S.card → L.card < T.card

namespace Data
variable (s : Data G D I S L k)

include s
omit [Fintype α] [Nontrivial α] in
lemma low (x) (hx : x ∈ L) : (N G I x).card ≤ k-1 := by
  obtain ⟨v,hv,hn⟩ := s.miss x hx
  have hdx := card_le_card (mono s.graph I x)
  have hdv := (s.lower v hv).trans (card_le_card (mono s.graph S v))
  have hk := s.pos
  have hm := s.size
  have hdeg := s.closed x (s.sub hx) v hv hn
  by_contra! ht
  have heq : N G I x = N D I x := eq_of_subset_of_card_le (mono s.graph I x) (by omega)
  have hnx : (N G I x).card = k := by omega
  have hb := s.bal
  obtain ⟨z,hz,hz'⟩ := s.full (by omega)
  have hget (w) (hw : w ∈ I) (hne : w ∉ N G I x) : w ∈ N G I z := by
    have hxw : ¬ D.Adj x w := fun e => hne (heq.symm ▸ mem_N.mpr ⟨hw,e⟩)
    have hdxw := s.closed x (s.sub hx) w hw hxw
    have hzw : D.Adj z w := by
      by_contra hn'
      have := card_le_card (mono s.graph I z)
      have := s.closed z hz w hw hn'
      have := (s.lower w hw).trans (card_le_card (mono s.graph S w))
      omega
    have hcol := eq_of_subset_of_card_le (mono s.graph S w)
      (by have := s.lower w hw; omega)
    have hgz : z ∈ N G S w := hcol.symm ▸ mem_N.mpr ⟨hz,hzw.symm⟩
    exact mem_N.mpr ⟨hw,(mem_N.mp hgz).2.symm⟩
  have hu : N G I x ∪ N G I z = I :=
    Subset.antisymm (union_subset (Apex.sub _ _ _) (Apex.sub _ _ _))
      (fun w hw => mem_union.mpr (or_iff_not_imp_left.mpr (hget w hw)))
  have hh := card_union_add_card_inter (N G I x) (N G I z)
  rw [hu] at hh
  exact s.meet x (s.sub hx) z hz hz' (by omega) (by omega)

omit [Fintype α] [Nontrivial α] in
lemma counts : S.card*k ≤ (∑ x ∈ L, (N G I x).card) +
    ∑ x ∈ S \ L, (N G I x).card := by
  have h := sum_le_sum (s := I) (fun v hv => s.lower v hv)
  rw [sum_const,smul_eq_mul,s.bal] at h
  have ht : (∑ x ∈ S, (N G I x).card) = ∑ y ∈ I, (N G S y).card := by
    simp only [N,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [adj_comm]
  rw [← sum_sdiff s.sub,add_comm] at ht
  exact h.trans_eq ht.symm

omit [Fintype α] [Nontrivial α] in
lemma total : L.card*k + L.card ≤ S.card + ∑ x ∈ L, (N G I x).card := by
  have hu := sum_le_sum (s := S \ L) (fun x hx => s.upper x (mem_sdiff.mp hx).1)
  rw [sum_const,smul_eq_mul] at hu
  have he := card_sdiff_add_card_eq_card s.sub
  linarith only [s.counts,hu,he,congrArg (· * k) he]

omit [Fintype α] [Nontrivial α] in
lemma half : 2*L.card ≤ S.card := by
  have h := sum_le_sum (s := L) (fun x hx => s.low x hx)
  rw [sum_const,smul_eq_mul] at h
  have hk := s.pos
  zify [show 1 ≤ k by omega] at h
  linarith only [h,s.total]

/- Equality in the degree-sum bound would confine the whole low set
to the neighbors of a single row. -/
omit [Fintype α] [Nontrivial α] in
lemma strict (x) (hx : x ∈ L) : (N D I x).card < L.card := by
  let T := N D I x
  have hh := card_sdiff_add_card_eq_card s.sub
  have hmiss (v) (hv : v ∈ I) (hn : v ∉ T) :
      T.card + (N D S v).card ≤ S.card ∧ S \ L ⊆ N D S v := by
    exact ⟨s.closed x (s.sub hx) v hv (fun e => hn (mem_N.mpr ⟨hv,e⟩)),
      fun y hy => mem_N.mpr ⟨(mem_sdiff.mp hy).1,(s.high y hy v hv).symm⟩⟩
  obtain ⟨v,hv,hn⟩ := s.miss x hx
  obtain ⟨h1,h2⟩ := hmiss v hv (fun h => hn (mem_N.mp h).2)
  have h3 := card_le_card h2
  change T.card < L.card
  by_contra! hge
  have hlt : L.card < T.card := by
    apply s.expand T (Apex.sub _ _ _) _ (by have := s.many; have := s.half; omega)
    intro y hy w hw
    by_contra h
    obtain ⟨h4,h5⟩ := hmiss w (mem_N.mp hw).1 h
    have he := eq_of_subset_of_card_le h5 (by omega)
    have hy' : y ∈ S \ L := he.symm ▸ mem_N.mpr ⟨s.sub hy,(s.graph (mem_N.mp hw).2).symm⟩
    exact (mem_sdiff.mp hy').2 hy
  omega

omit [Fintype α] [Nontrivial α] in
lemma tight : L.card = k ∧ S.card = 2*k := by
  have hhalf := s.half
  have hs := s.size
  have hm := s.many
  have hlt (x) (hx : x ∈ L) : (N G I x).card + 1 ≤ L.card :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (card_le_card (mono s.graph I x)) (s.strict x hx))
  have hl := sum_le_sum (s := L) hlt
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hl
  have h : L.card < ∑ x ∈ L, (N G I x).card := by
    refine lt_of_lt_of_le (s.expand (L.biUnion (N G I)) ?_ ?_ (by omega)) card_biUnion_le
    · exact biUnion_subset.mpr fun _ _ => Apex.sub _ _ _
    · exact fun _ hx => subset_biUnion_of_mem (N G I) hx
  have hl3 : 3 ≤ L.card := by nlinarith
  have he : L.card = k := by
    by_contra hn
    have hp := Nat.mul_lt_mul_of_lt_of_le (show 2 < L.card by omega)
      (show k-L.card ≤ k-L.card by omega) (show 0 < k-L.card by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at hp
    have := Nat.mul_le_mul_left L.card (show L.card ≤ k by omega)
    have := Nat.mul_le_mul_left 2 (show L.card ≤ k by omega)
    have := s.total
    omega
  rw [he] at hl
  have := s.total
  rw [he] at this
  exact ⟨he,by omega⟩

omit [Fintype α] [Nontrivial α] in
lemma degrees :
    (∀ x ∈ L, (N G I x).card = k-1) ∧
    (∀ x ∈ S \ L, (N G I x).card = k+1) ∧
    (∀ v ∈ I, (N G S v).card = k) := by
  obtain ⟨hl,hs⟩ := s.tight
  have hh : (S \ L).card = k := by have := card_sdiff_add_card_eq_card s.sub; omega
  have hk := s.pos
  have he : L.card*(k-1) + (S \ L).card*(k+1) = I.card*k := by
    rw [hl,hh,s.bal,hs]
    zify [show 1 ≤ k by omega]
    ring
  have ht : (∑ v ∈ I, (N G S v).card) =
      (∑ x ∈ L, (N G I x).card) + ∑ x ∈ S \ L, (N G I x).card := by
    rw [add_comm,sum_sdiff s.sub]
    simp only [N,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [adj_comm]
  have ha := sum_le_sum (s := L) (fun x hx => s.low x hx)
  have hb := sum_le_sum (s := S \ L) (fun x hx => s.upper x (mem_sdiff.mp hx).1)
  have hc := sum_le_sum (s := I) (fun x hx => s.lower x hx)
  rw [sum_const,smul_eq_mul] at ha hb hc
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun v hv => ?_⟩
  · by_contra h
    have h' := sum_lt_sum (s := L) (fun y hy => s.low y hy)
      ⟨x,hx,lt_of_le_of_ne (s.low x hx) h⟩
    rw [sum_const,smul_eq_mul] at h'
    omega
  · by_contra h
    have h' := sum_lt_sum (s := S \ L) (fun y hy => s.upper y (mem_sdiff.mp hy).1)
      ⟨x,hx,lt_of_le_of_ne (s.upper x (mem_sdiff.mp hx).1) h⟩
    rw [sum_const,smul_eq_mul] at h'
    omega
  · by_contra h
    have h' := sum_lt_sum (s := I) (fun y hy => s.lower y hy)
      ⟨v,hv,lt_of_le_of_ne (s.lower v hv) (Ne.symm h)⟩
    rw [sum_const,smul_eq_mul] at h'
    omega

/- A column missed by any low row has at most one low neighbor. -/
omit [Fintype α] [Nontrivial α] in
lemma outside {v : α} (hv : v ∈ I) {x : α} (hx : x ∈ L) (hn : ¬ G.Adj x v) :
    (N G L v).card ≤ 1 := by
  obtain ⟨hl,hs⟩ := s.tight
  have hhigh : S \ L ⊆ N D S v := fun y hy =>
    mem_N.mpr ⟨(mem_sdiff.mp hy).1,(s.high y hy v hv).symm⟩
  have hlow : N G L v ⊆ N D S v := fun y hy =>
    mem_N.mpr ⟨s.sub (mem_N.mp hy).1,s.graph (mem_N.mp hy).2⟩
  have hdeg := card_le_card (union_subset hhigh hlow)
  rw [card_union_of_disjoint (sdiff_disjoint.mono_right (Apex.sub _ _ _))] at hdeg
  have hne : ¬ D.Adj x v := by
    have he : N G I x = N D I x := eq_of_subset_of_card_le (mono s.graph I x)
      (by have := s.degrees.1 x hx; have := s.strict x hx; omega)
    exact fun e => hn (mem_N.mp (he.symm ▸ mem_N.mpr ⟨hv,e⟩ : v ∈ N G I x)).2
  have := s.closed x (s.sub hx) v hv hne
  have := (s.degrees.1 x hx).symm.le.trans (card_le_card (mono s.graph I x))
  have := card_sdiff_add_card_eq_card s.sub
  omega

/- There are at least k−2 columns adjacent to the entire low set.
Every other column is adjacent to at most one low row. -/
omit [Fintype α] [Nontrivial α] in
lemma common (T : Finset α) (ht : ∀ v, v ∈ T ↔ v ∈ I ∧ ∀ x ∈ L, G.Adj x v) :
    k-2 ≤ T.card := by
  obtain ⟨hl,hs⟩ := s.tight
  have hk := s.pos
  have hti : T ⊆ I := fun _ h => ((ht _).mp h).1
  have hu := sum_le_sum (s := T) (fun v _ => card_le_card (Apex.sub G L v))
  have ho : ∀ v ∈ I \ T, (N G L v).card ≤ 1 := by
    intro v hv
    obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
    have h : ¬∀ x ∈ L, G.Adj x v := fun h => hn ((ht v).mpr ⟨hv',h⟩)
    push Not at h
    obtain ⟨x,hx,hx'⟩ := h
    exact s.outside hv' hx hx'
  have h := sum_le_sum ho
  rw [sum_const,smul_eq_mul] at h hu
  have hsum : (∑ v ∈ I, (N G L v).card) = L.card*(k-1) := by
    have h1 : (∑ v ∈ I, (N G L v).card) = ∑ x ∈ L, (N G I x).card := by
      simp only [N,card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [adj_comm]
    rw [h1,sum_congr rfl s.degrees.1,sum_const,smul_eq_mul]
  rw [← sum_sdiff hti,hl] at hsum
  rw [hl] at hu
  have hc := card_sdiff_add_card_eq_card hti
  rw [s.bal,hs] at hc
  by_contra! ht'
  have hm : T.card + 3 ≤ k := by omega
  have hh := Nat.mul_le_mul_right (k-1) hm
  zify [show 1 ≤ k by omega] at hsum hh
  linarith

omit [Fintype α] [Nontrivial α] in
lemma impossible : False := by
  obtain ⟨hl,hs⟩ := s.tight
  obtain ⟨hlo,hhi,hcol⟩ := s.degrees
  have hk := s.pos
  let T := I.filter fun v => ∀ x ∈ L, G.Adj x v
  have ht (v) : v ∈ T ↔ v ∈ I ∧ ∀ x ∈ L, G.Adj x v := mem_filter
  have hti : T ⊆ I := filter_subset _ _
  have hlarge := s.common T ht
  have hsub (x) (hx : x ∈ L) : T ⊆ N G I x :=
    fun v hv => mem_N.mpr ⟨hti hv,((ht _).mp hv).2 x hx⟩
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < L.card)
  have hsmall := (card_le_card (hsub y hy)).trans_eq (hlo y hy)
  suffices hall : ∀ x ∈ L, N G I x ⊆ T by
    have := s.expand T hti hall (by omega)
    omega
  intro x hx v hv
  by_contra hn
  have hv' := (mem_N.mp hv).1
  obtain ⟨z,hz,hzl⟩ := not_subset.mp (show ¬ N G S v ⊆ L from fun h => hn
    ((ht v).mpr ⟨hv',fun a ha => (mem_N.mp
      ((eq_of_subset_of_card_le h (by rw [hl,hcol v hv'])).symm ▸ ha :
        a ∈ N G S v)).2.symm⟩))
  have hzs := (mem_N.mp hz).1
  have hmiss : Disjoint (N G I z) T := by
    apply Finset.disjoint_left.mpr
    intro w hw hwt
    have hsub' : L ⊆ N G S w := fun a ha =>
      mem_N.mpr ⟨s.sub ha,(((ht w).mp hwt).2 a ha).symm⟩
    have he := eq_of_subset_of_card_le hsub' (by rw [hl,hcol w (hti hwt)])
    exact hzl (he.symm ▸ (mem_N.mpr ⟨hzs,(mem_N.mp hw).2.symm⟩ : z ∈ N G S w))
  have hle := card_le_card (show N G I x ∩ N G I z ⊆ N G I x \ T from fun w hw =>
    mem_sdiff.mpr ⟨(mem_inter.mp hw).1,Finset.disjoint_left.mp hmiss (mem_inter.mp hw).2⟩)
  have hpos := card_pos.mpr (show (N G I x ∩ N G I z).Nonempty from
    ⟨v,mem_inter.mpr ⟨hv,mem_N.mpr ⟨hv',(mem_N.mp hz).2.symm⟩⟩⟩)
  rw [card_sdiff_of_subset (hsub x hx),hlo x hx] at hle
  exact s.meet x (s.sub hx) z hzs (hhi z (mem_sdiff.mpr ⟨hzs,hzl⟩))
    (by rw [hlo x hx]; omega) (by omega)

end Data

/- Strict expansion of the row set follows by applying one-toughness
to the columns outside T. -/
lemma rows_expand (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G)
    (hi : G.IsIndepSet (I : Set α)) (hd : Disjoint I S) (hu : I ∪ S = univ)
    (hb : I.card = S.card) (hl : L ⊆ S) (hne : L.Nonempty) :
    ∀ T ⊆ I, (∀ x ∈ L, N G I x ⊆ T) → L.card < S.card → L.card < T.card := by
  intro T ht htt hlt
  by_contra! hle
  have hn : (I \ T).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset ht]; omega)
  have ha (u) (h : u ∈ I \ T) (v) (e : G.Adj u v) : v ∈ S \ L := by
    obtain ⟨hi',hnt⟩ := mem_sdiff.mp h
    have hsv := (mem_union.mp (hu.symm ▸ mem_univ v : v ∈ I ∪ S)).resolve_left
      (fun hv => hi hi' hv e.ne e)
    exact mem_sdiff.mpr ⟨hsv,fun hv => hnt (htt v hv (mem_N.mpr ⟨hi',e.symm⟩))⟩
  obtain ⟨h1,h2⟩ := wow199_independent_expansion G hconn hκ hno _ _ hn
    (hd.mono sdiff_subset sdiff_subset) ha
  have he := h2 (by rw [card_sdiff_of_subset ht,card_sdiff_of_subset hl] at h1 ⊢; omega)
  obtain ⟨x,hx⟩ := hne
  rcases mem_union.mp (he.symm ▸ mem_univ x : x ∈ (I \ T) ∪ (S \ L)) with h | h
  · exact Finset.disjoint_right.mp hd (hl hx) (mem_sdiff.mp h).1
  · exact (mem_sdiff.mp h).2 hx

end WOW199.BalancedClosure

namespace WOW199
open SimpleGraph Finset Apex IndependentClosure

/-- The balanced independent-set theorem through part size 2κ,
with no restrictions on edges inside the other part. -/
theorem wow199_traceable_of_balanced_indep_two_kappa
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G)
    (I : Finset α) (hi : G.IsIndepSet (I : Set α))
    (hbal : 2*I.card = Fintype.card α) (hsize : I.card ≤ 2*vertexConnectivity G) :
    HasHamiltonianPath G := by
  classical
  by_contra hno
  set k := vertexConnectivity G
  let S := univ \ I
  have hd : Disjoint I S := disjoint_sdiff
  have hu : I ∪ S = univ := union_sdiff_of_subset (subset_univ _)
  have hb : I.card = S.card := by
    have h := card_union_of_disjoint hd
    rw [hu,card_univ] at h
    omega
  have ht : largestInducedTreeSize G ≤ k+2 := by omega
  have hup (x) (_ : x ∈ S) : (N G I x).card ≤ k+1 := by
    have := card_add_one_le_largestInducedTreeSize_of_star x (N G I x)
      (fun _ h => (mem_N.mp h).2) (hi.mono (Apex.sub _ _ _))
    omega
  have hfull (hs : S.card = 2*k) : ∃ x ∈ S, (N G I x).card = k+1 := by
    obtain ⟨hc,hr⟩ := BalancedClosure.isolated hi hd hu
    by_contra! hn
    exact hno (wow199_traceable_of_cut_no_full_row G hκ hk S (by omega)
      (hc.trans hb) (fun x hx => (hr x).trans (by have := hup x hx; have := hn x hx; omega)))
  obtain ⟨D,hgd,hdi,hnoD,hcl⟩ := maximal_extension hno I S hi hu
  let L := S.filter fun x => ∃ v ∈ I, ¬ D.Adj x v
  have hL : L ⊆ S := filter_subset _ _
  have hhigh (x) (hx : x ∈ S \ L) (v) (hv : v ∈ I) : D.Adj x v := by
    obtain ⟨hxs,hn⟩ := mem_sdiff.mp hx
    exact Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hxs,v,hv,h⟩)
  have hmany : 2 ≤ L.card := by
    by_contra! h
    have hj : ∀ x ∈ S \ L, ∀ y ∈ I ∪ L, D.Adj x y := by
      intro x hx y hy
      rcases mem_union.mp hy with hy | hy
      · exact hhigh x hx y hy
      obtain ⟨hxs,hxl⟩ := mem_sdiff.mp hx
      by_contra hxy
      have hsum := hcl x (Finset.disjoint_right.mp hd hxs) y
        (fun he => hxl (he ▸ hy)) hxy
      rw [filter_true_of_mem (hhigh x hx),card_erase_of_mem (hL hy)] at hsum
      have := card_pos.mpr (show S.Nonempty from ⟨x,hxs⟩)
      omega
    have ha (J : Finset α) (hj : D.IsIndepSet (J : Set α)) : J.card ≤ I.card := by
      by_contra! h
      exact hno (wow199_traceable_of_majority_independent G hconn hκ J
        (fun _ h1 _ h2 hne e => hj h1 h2 hne (hgd e)) (by omega))
    have hc : S \ L ∪ (I ∪ L) = univ := by
      rw [union_left_comm,sdiff_union_of_subset hL,hu]
    exact hnoD (large_join (hconn.mono hgd) hc hj _ ha
      (by have := card_sdiff_add_card_eq_card hL; omega) (card_le_card subset_union_left))
  have data : BalancedClosure.Data G D I S L k := by
    refine ⟨hk,hb,by omega,hL,hmany,hgd,hup,column_bound hi hu (min_degree G),hfull,
      fun x hx z hz => BalancedClosure.overlap ht hi (Finset.disjoint_right.mp hd hx)
        (Finset.disjoint_right.mp hd hz),fun _ h => (mem_filter.mp h).2,hhigh,?_,
      BalancedClosure.rows_expand hconn hκ hno hi hd hu hb hL (card_pos.mp (by omega))⟩
    intro x hx v hv e
    have hxi := Finset.disjoint_right.mp hd hx
    exact (hcl x hxi v (fun he => hxi (he ▸ hv)) e).trans (card_le_card (erase_subset _ _))
  exact data.impossible

end WOW199
