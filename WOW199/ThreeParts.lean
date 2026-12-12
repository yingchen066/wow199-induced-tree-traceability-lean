/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.BlockGrowth
public import WOW199.WoodallHopping

/-!
# Three Hamiltonian parts

In a chain of three parts, the middle cycle has two sets of possible
attachments. No spanning path of that cycle can join the two sets in a
counterexample. In particular their cyclic successors are anticomplete.
-/

@[expose] public section
namespace WOW199.ThreeParts
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]
  {G : SimpleGraph α} {L M R X Y : Finset α} {C : List α}

/-- The two outer parts have no edge between them. -/
structure Chain (G : SimpleGraph α) (L M R : Finset α) : Prop where
  left : (G.induce (L : Set α)).IsHamiltonian
  middle : (G.induce (M : Set α)).IsHamiltonian
  right : (G.induce (R : Set α)).IsHamiltonian
  lm : Disjoint L M
  rm : Disjoint R M
  lr : Disjoint L R
  cover : L ∪ M ∪ R = univ
  apart : ∀ u ∈ L, ∀ v ∈ R, ¬G.Adj u v

lemma Chain.flip (s : Chain G L M R) : Chain G R M L :=
  ⟨s.right,s.middle,s.left,s.rm,s.lm,s.lr.symm,
    by rw [show R ∪ M ∪ L = L ∪ M ∪ R by ac_rfl,s.cover],
    fun _ h _ h' e => s.apart _ h' _ h e.symm⟩

noncomputable def ports (G : SimpleGraph α) (M L : Finset α) :=
  M.filter (fun u => ∃ v ∈ L, G.Adj u v)

omit [Fintype α] [DecidableEq α] in
@[simp] lemma mem_ports {u : α} : u ∈ ports G M L ↔ u ∈ M ∧ ∃ v ∈ L, G.Adj u v := mem_filter

omit [Fintype α] [DecidableEq α] in
lemma sub : ports G M L ⊆ M := filter_subset _ _

lemma Chain.location (s : Chain G L M R) {u : α} : u ∈ L ∨ u ∈ M ∨ u ∈ R := by
  have h : u ∈ L ∪ M ∪ R := s.cover.symm ▸ mem_univ _
  simpa only [mem_union,or_assoc] using h

lemma Chain.size [Nontrivial α] (s : Chain G L M R) :
    vertexConnectivity G ≤ (ports G M L).card := by
  obtain ⟨l⟩ := s.left.nonempty
  obtain ⟨r⟩ := s.right.nonempty
  have hout : r.1 ∉ L ∪ ports G M L := fun hr =>
    (mem_union.mp hr).elim (fun h => disjoint_left.mp s.lr h r.2)
      (fun h => disjoint_left.mp s.rm r.2 (sub h))
  have hn (u) (hu : u ∈ L) (v) (e : G.Adj u v) : v ∈ L ∪ ports G M L := by
    rcases s.location (u := v) with h | h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_ports.mpr ⟨h,u,hu,e.symm⟩)
    · exact (s.apart u hu v h e).elim
  have h := CycleSplice.cut (show L.Nonempty from ⟨l.1,l.2⟩)
    (show L ⊆ L ∪ ports G M L from subset_union_left) ⟨_,hout⟩ hn
  exact h.trans (card_le_card (fun _ h => (mem_union.mp (mem_sdiff.mp h).1).resolve_left
    (mem_sdiff.mp h).2))

lemma Chain.forbid (s : Chain G L M R) (hno : ¬HasHamiltonianPath G)
    {P : List α} (hp : P ≠ []) (hn : P.Nodup) (hc : P.IsChain G.Adj)
    (hm : ∀ v, v ∈ P ↔ v ∈ M) (hu : P.head hp ∈ ports G M L)
    (hv : P.getLast hp ∈ ports G M R) : False := by
  obtain ⟨l,hl,el⟩ := (mem_ports.mp hu).2
  obtain ⟨r,hr,er⟩ := (mem_ports.mp hv).2
  obtain ⟨Q,hq,hnd,hc',hm',he⟩ := CycleSplice.cycle s.left l hl
  have hh : CycleSplice.starts G (L ∪ M) (P.getLast hp) := by
    refine ⟨P.reverse ++ Q,by simp [hq],?_,?_,?_,by
      rw [List.head_append_of_ne_nil (by simpa using hp),List.head_reverse]⟩
    · apply List.nodup_append.mpr
      refine ⟨List.nodup_reverse.mpr hn,hnd,?_⟩
      rintro a ha b hb rfl
      exact disjoint_left.mp s.lm ((hm' _).mp hb) ((hm _).mp (List.mem_reverse.mp ha))
    · apply MinimumCut.append_chain (List.isChain_reverse.mpr (hc.imp fun _ _ e => e.symm)) hc'
      intro _ _
      rw [List.getLast_reverse,he]
      exact el
    · intro v
      simp only [List.mem_append,List.mem_reverse,hm,hm',mem_union,or_comm]
  obtain ⟨_,T,_,ht,ht',hmT,_⟩ := Blocks.splice hh (CycleSplice.cycle s.right r hr)
    (disjoint_union_left.mpr ⟨s.lr,s.rm.symm⟩) er
  let : Nonempty α := ⟨l⟩
  exact hno (hasHamiltonianPath_of_chain T ht ht' (fun v => (hmT _).mpr (s.cover.symm ▸ mem_univ _)))

omit [Fintype α] in
lemma cycle_list (h : (G.induce (M : Set α)).IsHamiltonian) (h3 : 3 ≤ M.card) :
    ∃ C : List α, IsSimpleCycle G C ∧ ∀ v, v ∈ C ↔ v ∈ M := by
  obtain ⟨v⟩ := h.nonempty
  have hnt : Nontrivial ↥(M : Set α) := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    change 1 < Fintype.card ↥M
    rw [Fintype.card_coe]; omega
  obtain ⟨p,hp⟩ := h.exists_isHamiltonianCycle v
  let e : (G.induce (M : Set α)) →g G := ⟨Subtype.val,fun ha => ha⟩
  let q := p.dropLast.map e
  have hn : q.support.Nodup := by
    unfold q
    rw [Walk.support_map]
    exact hp.isHamiltonian_dropLast.isPath.support_nodup.map
      (show Function.Injective e from Subtype.val_injective)
  have hm (u) : u ∈ q.support ↔ u ∈ M := by
    unfold q
    rw [Walk.support_map,List.mem_map]
    constructor
    · rintro ⟨w,_,rfl⟩
      exact w.2
    · intro hu
      exact ⟨⟨u,hu⟩,hp.isHamiltonian_dropLast.mem_support _,rfl⟩
  refine ⟨q.support,⟨?_,hn,q.isChain_adj_support,?_⟩,hm⟩
  · rwa [← List.toFinset_card_of_nodup hn,show q.support.toFinset = M by ext u; simp [hm]]
  · intro hq
    rw [q.getLast_support,q.head_support]
    exact p.adj_penultimate hp.isCycle.not_nil

lemma Chain.next (s : Chain G L M R) (hno : ¬HasHamiltonianPath G)
    (hc : IsSimpleCycle G C) (hm : ∀ v, v ∈ C ↔ v ∈ M) {u : α}
    (hx : u ∈ ports G M L) : cycSucc C u ∉ ports G M R := by
  obtain ⟨P,h2,_,hn,hp,hmem,h1,hend,_⟩ := path_of_cycle_open hc ((hm u).mpr (sub hx))
  intro hy
  apply s.flip.forbid hno (List.ne_nil_of_length_pos (by omega : 0 < P.length)) hn hp
    (fun v => (hmem v).trans (hm v))
  · rwa [h1]
  · rwa [hend]

lemma Chain.no_chord (s : Chain G L M R) (hno : ¬HasHamiltonianPath G)
    (hc : IsSimpleCycle G C) (hm : ∀ v, v ∈ C ↔ v ∈ M) {u v : α}
    (hx : u ∈ ports G M L) (hy : v ∈ ports G M R) :
    ¬ G.Adj (cycSucc C u) (cycSucc C v) := by
  intro e
  have hu := (hm u).mpr (sub hx)
  have hv := (hm v).mpr (sub hy)
  have huv : u ≠ v := fun he => e.ne (congrArg _ he)
  have hns : v ≠ cycSucc C u := fun he => s.next hno hc hm hx (he ▸ hy)
  have hnp : v ≠ cycPred C u := by
    intro h
    have hp : 0 < C.length := by have := hc.1; omega
    have h' : cycSucc C v = u := by rw [h,cycSucc_cycPred hc.2.1 hp hu]
    exact s.flip.next hno hc hm hy (h'.symm ▸ hx)
  obtain ⟨P,h2,_,hn,hp,hmem,h1,hend,_⟩ := path_of_cycle_succ_adj hc hu hv huv hns hnp e
  exact s.forbid hno (List.ne_nil_of_length_pos (by omega : 0 < P.length)) hn hp
    (fun w => (hmem w).trans (hm w)) (h1.symm ▸ hx) (hend.symm ▸ hy)

omit [Fintype α] in
lemma succ_inj (hc : IsSimpleCycle G C) {u v : α} (hu : u ∈ C) (hv : v ∈ C)
    (he : cycSucc C u = cycSucc C v) : u = v := by
  have hp : 0 < C.length := by have := hc.1; omega
  exact (cycPred_cycSucc hc.2.1 hp hu).symm.trans
    ((congrArg (cycPred C) he).trans (cycPred_cycSucc hc.2.1 hp hv))

/- Every nonempty proper subset of the vertices of a cycle has an exit
in the given orientation. -/
omit [Fintype α] in
lemma exit (hc : IsSimpleCycle G C) (hm : ∀ v, v ∈ C ↔ v ∈ M)
    (hne : X.Nonempty) (hs : X ⊂ M) : ∃ x ∈ X, cycSucc C x ∉ X := by
  by_contra! h
  have hp : 0 < C.length := by have := hc.1; omega
  have hall (i : ℕ) (hi : i < C.length) (hx : C[i] ∈ X)
      (j : ℕ) (hj : j < C.length) (hle : i ≤ j) : C[j] ∈ X := by
    induction j,hle using Nat.le_induction with
    | base => exact hx
    | succ j hle ih =>
      have hj' : j < C.length := by omega
      have he := h _ (ih hj')
      simp only [cycSucc_idx hc.2.1 hp hj',Nat.mod_eq_of_lt hj] at he
      exact he
  obtain ⟨u,hu⟩ := hne
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((hm _).mpr (hs.1 hu))
  have hl : C.length-1 < C.length := by omega
  have h0 := h _ (hall i hi hu _ hl (by omega))
  simp only [cycSucc_idx hc.2.1 hp hl,show C.length-1+1 = C.length by omega,Nat.mod_self] at h0
  apply hs.2
  intro v hv
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((hm _).mpr hv)
  exact hall 0 hp h0 j hj (Nat.zero_le _)

omit [Fintype α] in
lemma separated_sides (hc : IsSimpleCycle G C) (hm : ∀ v, v ∈ C ↔ v ∈ M)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hxs : X ⊆ M) (hys : Y ⊆ M)
    (hd : Disjoint X Y) (hxy : ∀ x ∈ X, cycSucc C x ∉ Y)
    (hyx : ∀ y ∈ Y, cycSucc C y ∉ X) :
    X.card + Y.card + 2 ≤ M.card := by
  obtain ⟨x,hx',hxx⟩ := exit hc hm hx ⟨hxs,fun h =>
    let ⟨v,hv⟩ := hy
    disjoint_left.mp hd (h (hys hv)) hv⟩
  obtain ⟨y,hy',hyy⟩ := exit hc hm hy ⟨hys,fun h =>
    let ⟨v,hv⟩ := hx
    disjoint_left.mp hd hv (h (hxs hv))⟩
  have hne : cycSucc C x ≠ cycSucc C y := fun e => disjoint_left.mp hd hx'
    ((succ_inj hc ((hm x).mpr (hxs hx')) ((hm y).mpr (hys hy')) e).symm ▸ hy')
  have hp : 0 < C.length := by have := hc.1; omega
  have hmem (u) : cycSucc C u ∈ M := (hm _).mp (cycSucc_mem hp _)
  have hs : insert (cycSucc C x) (insert (cycSucc C y) (X ∪ Y)) ⊆ M :=
    insert_subset (hmem x) (insert_subset (hmem y) (union_subset hxs hys))
  have ht := card_le_card hs
  rw [card_insert_of_notMem (by simp [hne,hxx,hxy x hx']),
    card_insert_of_notMem (by simp [hyy,hyx y hy']),card_union_of_disjoint hd] at ht
  exact ht

variable [Nontrivial α]

/-- An independent set in M avoiding both outer parts gives one
component per vertex, in addition to the two outer components. -/
lemma Chain.isolated (s : Chain G L M R) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) {I : Finset α} (hs : I ⊆ M)
    (hi : G.IsIndepSet (I : Set α)) (hl : Disjoint I (ports G M L))
    (hr : Disjoint I (ports G M R)) (hpos : 0 < M.card - I.card) :
    2 * I.card + 2 ≤ M.card := by
  obtain ⟨⟨a,ha⟩⟩ := s.left.nonempty
  obtain ⟨⟨b,hb⟩⟩ := s.right.nonempty
  change a ∈ L at ha
  change b ∈ R at hb
  let S := M \ I
  let H := G.induce ((S : Set α)ᶜ)
  let J := insert a (insert b I)
  have hdis : Disjoint J S := by
    apply disjoint_insert_left.mpr
    refine ⟨fun h => disjoint_left.mp s.lm ha (mem_sdiff.mp h).1,?_⟩
    exact disjoint_insert_left.mpr ⟨fun h => disjoint_left.mp s.rm hb (mem_sdiff.mp h).1,
      disjoint_sdiff⟩
  let f : α → α := fun u => if u ∈ L then a else if u ∈ R then b else u
  have hI (u) (hu : u ∈ I) : f u = u := by
    have hx := disjoint_right.mp s.lm (hs hu)
    have hy := disjoint_right.mp s.rm (hs hu)
    simp [f,hx,hy]
  have fid (u) (hu : u ∈ J) : f u = u := by
    rcases mem_insert.mp hu with rfl | hu
    · simp [f,ha]
    rcases mem_insert.mp hu with rfl | hu
    · simp [f,hb,disjoint_right.mp s.lr hb]
    exact hI _ hu
  have avoid (u : α) (hu : u ∈ I) (v) (hv : v ∉ S) (e : G.Adj u v) : False := by
    rcases s.location (u := v) with h | h | h
    · exact disjoint_left.mp hl hu (mem_ports.mpr ⟨hs hu,v,h,e⟩)
    · have hv' : v ∈ I := by by_contra h'; exact hv (mem_sdiff.mpr ⟨h,h'⟩)
      exact hi hu hv' e.ne e
    · exact disjoint_left.mp hr hu (mem_ports.mpr ⟨hs hu,v,h,e⟩)
  have edge (u v : ↥((S : Set α)ᶜ)) (e : H.Adj u v) : f u.1 = f v.1 := by
    have outer (y z : ↥((S : Set α)ᶜ)) (e : H.Adj y z) : y.1 ∈ L ∨ y.1 ∈ R := by
      rcases s.location (u := y.1) with h | h | h
      · exact Or.inl h
      · have hy : y.1 ∈ I := by by_contra h'; exact y.2 (mem_sdiff.mpr ⟨h,h'⟩)
        exact (avoid _ hy _ z.2 e).elim
      · exact Or.inr h
    rcases outer u v e with h | h <;> rcases outer v u e.symm with h' | h'
    · simp [f,h,h']
    · exact (s.apart _ h _ h' e).elim
    · exact (s.apart _ h' _ h e.symm).elim
    · simp [f,h,h',disjoint_right.mp s.lr h,disjoint_right.mp s.lr h']
  have walk {u v} (p : H.Walk u v) : f u.1 = f v.1 := by
    induction p with
    | nil => rfl
    | cons e _ ih => exact (edge _ _ e).trans ih
  let j : ↥J → ↥((S : Set α)ᶜ) := fun u => ⟨u.1,disjoint_left.mp hdis u.2⟩
  let g := fun u => H.connectedComponentMk (j u)
  have hg : Function.Injective g := by
    intro u v h
    obtain ⟨p⟩ := ConnectedComponent.exact h
    exact Subtype.ext ((fid _ u.2).symm.trans ((walk p).trans (fid _ v.2)))
  have hle := Nat.card_le_card_of_injective g hg
  have hpos' : S.Nonempty := card_pos.mp (by rwa [show S = M \ I from rfl,card_sdiff_of_subset hs])
  have hh := hle.trans (wow199_one_tough_of_not_traceable G hconn hκ hno S hpos')
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hh
  have hab : a ≠ b := fun e => disjoint_left.mp s.lr (e ▸ ha) hb
  have hai : a ∉ I := fun h => disjoint_left.mp s.lm ha (hs h)
  have hbi : b ∉ I := fun h => disjoint_left.mp s.rm hb (hs h)
  unfold J S at hh
  rw [card_insert_of_notMem (by simp [hab,hai]),card_insert_of_notMem hbi,
    card_sdiff_of_subset hs] at hh
  omega

/-- All partners of a common attachment avoid both outer parts. The
strict rotation bound applies with the attachment fixed at the end. -/
theorem Chain.common (s : Chain G L M R) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 3 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) {x : α} (hx : x ∈ ports G M L) (hy : x ∈ ports G M R) :
    vertexConnectivity G + 1 + (ports G M L ∪ ports G M R).card ≤ M.card := by
  let T := ports G M L ∪ ports G M R
  let W := M \ T
  have hs : T ⊆ M := union_subset sub sub
  have hc : W.card + T.card = M.card := card_sdiff_add_card_eq_card hs
  by_contra! hn
  obtain ⟨n,⟨p⟩⟩ := Rotation.of_start (CycleSplice.cycle s.middle x (sub hx))
  have allow (q : Rotation.Path G M x n) : q.v 0 ∈ W := by
    obtain ⟨P,hp,hnd,hchain,hm,hh,ht⟩ := q.as_list
    refine mem_sdiff.mpr ⟨q.mem 0 (Nat.zero_le _),fun h => ?_⟩
    rcases mem_union.mp h with h | h
    · exact s.forbid hno hp hnd hchain hm (hh.symm ▸ h) (ht.symm ▸ hy)
    · exact s.flip.forbid hno hp hnd hchain hm (hh.symm ▸ h) (ht.symm ▸ hx)
  have inside (u) (hu : u ∈ W) (v) (e : G.Adj u v) : v ∈ M := by
    obtain ⟨hum,hut⟩ := mem_sdiff.mp hu
    rcases s.location (u := v) with h | h | h
    · exact (hut (mem_union_left _ (mem_ports.mpr ⟨hum,v,h,e⟩))).elim
    · exact h
    · exact (hut (mem_union_right _ (mem_ports.mpr ⟨hum,v,h,e⟩))).elim
  have ht : Rotation.Tight G M x n (vertexConnectivity G) W :=
    ⟨hk,by change M.card < vertexConnectivity G + 1 + T.card at hn; omega,
      allow,sdiff_subset,fun h => (mem_sdiff.mp h).2 (mem_union_left _ hx),
      inside,fun u _ => IndependentClosure.min_degree G u⟩
  obtain ⟨a⟩ := s.left.nonempty
  exact ht.contradiction p ⟨a.1,disjoint_left.mp s.lm a.2⟩ hconn hκ hno

theorem Chain.middle_bound (s : Chain G L M R) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 3 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) : 2 * vertexConnectivity G + 2 ≤ M.card := by
  let X := ports G M L
  let Y := ports G M R
  have hx : vertexConnectivity G ≤ X.card := s.size
  have hy : vertexConnectivity G ≤ Y.card := s.flip.size
  have hxs : X ⊆ M := sub
  have hys : Y ⊆ M := sub
  have := card_le_card hxs
  obtain ⟨C,hc,hm⟩ := cycle_list s.middle (by omega)
  by_cases hd : Disjoint X Y
  · have hnx : X.Nonempty := card_pos.mp (by omega)
    have hny : Y.Nonempty := card_pos.mp (by omega)
    have := separated_sides hc hm hnx hny hxs hys hd
      (fun _ => s.next hno hc hm) (fun _ => s.flip.next hno hc hm)
    omega
  by_contra! hsmall
  obtain ⟨z,hzx,hzy⟩ := not_disjoint_iff.mp hd
  have hbound : vertexConnectivity G + 1 + (X ∪ Y).card ≤ M.card :=
    s.common hconn hκ hk hno hzx hzy
  have heq : X = Y :=
    (eq_of_subset_of_card_le (show X ⊆ X ∪ Y from subset_union_left) (by omega)).trans
      (eq_of_subset_of_card_le (show Y ⊆ X ∪ Y from subset_union_right) (by omega)).symm
  let I := X.image (cycSucc C)
  have hcard : I.card = X.card := card_image_of_injOn (fun u hu v hv =>
    succ_inj hc ((hm u).mpr (hxs hu)) ((hm v).mpr (hxs hv)))
  have hsub : I ⊆ M := by
    intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact (hm _).mp (cycSucc_mem (by have := hc.1; omega) v)
  have hi : G.IsIndepSet (I : Set α) := by
    intro u hu v hv _
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (show u ∈ I from hu)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (show v ∈ I from hv)
    exact s.no_chord hno hc hm ha (show b ∈ Y by rwa [← heq])
  have hdis : Disjoint I Y := by
    apply Finset.disjoint_left.mpr
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact s.next hno hc hm ha
  have hdis' : Disjoint I X := by rwa [heq]
  have hpos : 0 < M.card - I.card := by
    have := card_le_card (union_subset hsub hxs)
    rw [card_union_of_disjoint hdis'] at this
    omega
  have := s.isolated hconn hκ hno hsub hi hdis' hdis hpos
  omega

end WOW199.ThreeParts
