/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.AlphaK3Subcases
public import WOW199.TightCut

/-!
# Equality at a minimum vertex cut

A minimum cut with as many components as vertices has at most one non-clique
component. Its rooted branch weights are at most two. Use the two-path
cover theorem there and thread the other cliques between the cut vertices.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
namespace MinimumCut
variable {α ι : Type*} [DecidableEq α] {G : SimpleGraph α}

omit [DecidableEq α] in
lemma append_chain {L R : List α} (hl : L.IsChain G.Adj) (hr : R.IsChain G.Adj)
    (h : ∀ (hL : L ≠ []) (hR : R ≠ []), G.Adj (L.getLast hL) (R.head hR)) :
    (L ++ R).IsChain G.Adj := by
  apply List.isChain_append.mpr
  refine ⟨hl,hr,?_⟩
  by_cases hL : L = []
  · simp [hL]
  by_cases hR : R = []
  · simp [hR]
  simpa [List.getLast?_eq_some_getLast hL,List.head?_eq_some_head hR] using h hL hR

private lemma through (D : ι → Finset α)
    (hsep : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (C : Finset ι) (S : Finset α) (hsize : S.card = C.card+1)
    (hout : ∀ i ∈ C, Disjoint (D i) S)
    (hpass : ∀ i ∈ C, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ B : List α, ∃ hb : B ≠ [], B.Nodup ∧ B.IsChain G.Adj ∧
        (∀ u, u ∈ B ↔ u ∈ D i) ∧ G.Adj x (B.head hb) ∧ G.Adj (B.getLast hb) y)
    (x y : α) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y ∨ C = ∅) :
    ∃ L : List α, ∃ hl : L ≠ [], L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ u, u ∈ L ↔ u ∈ S ∨ ∃ i ∈ C, u ∈ D i) ∧ L.head hl = x ∧ L.getLast hl = y := by
  classical
  induction C using Finset.induction_on generalizing S x with
  | empty =>
    have he := eq_singleton_iff_unique_mem.mpr
      (show x ∈ S ∧ ∀ z ∈ S, z = x from ⟨hx,fun _ hz =>
        card_le_one_iff.mp (by simpa using hsize.le) hz hx⟩)
    have : y = x := mem_singleton.mp (he ▸ hy)
    exact ⟨[x],by simp,by simp,by simp,by simp [he],rfl,this.symm⟩
  | @insert i C hi ih =>
    rw [card_insert_of_notMem hi] at hsize
    have hne := hxy.resolve_right (insert_ne_empty _ _)
    have hys : y ∈ S.erase x := mem_erase.mpr ⟨hne.symm,hy⟩
    have hs : (S.erase x).card = C.card+1 := by rw [card_erase_of_mem hx]; omega
    obtain ⟨z,hz,hzy⟩ : ∃ z ∈ S.erase x, z ≠ y ∨ C = ∅ := by
      by_cases hc : C = ∅
      · exact ⟨y,hys,.inr hc⟩
      have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hc)
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((S.erase x).erase y).card by
        rw [card_erase_of_mem hys]; omega)
      exact ⟨z,mem_of_mem_erase hz,.inl (ne_of_mem_erase hz)⟩
    obtain ⟨B,hb,hbn,hbc,hbm,hxb,hbz⟩ := hpass i (mem_insert_self _ _) x hx z
      (mem_of_mem_erase hz) (ne_of_mem_erase hz).symm
    obtain ⟨L,hl,hln,hlc,hlm,hlx,hly⟩ := ih (S.erase x) hs
      (fun j hj => (hout j (mem_insert_of_mem hj)).mono_right (erase_subset _ _))
      (fun j hj u hu v hv => hpass j (mem_insert_of_mem hj) u (mem_of_mem_erase hu)
        v (mem_of_mem_erase hv)) z hz hys hzy
    have hbl : List.Disjoint B L := by
      intro u hu hv
      rcases (hlm u).mp hv with hv | ⟨j,hj,hvj⟩
      · exact Finset.disjoint_left.mp (hout i (mem_insert_self _ _)) ((hbm u).mp hu)
          (mem_of_mem_erase hv)
      · exact Finset.disjoint_left.mp (hsep i j (fun he => hi (he.symm ▸ hj)))
          ((hbm u).mp hu) hvj
    have hxB : x ∉ B := fun h => Finset.disjoint_left.mp (hout i (mem_insert_self _ _))
      ((hbm x).mp h) hx
    have hxL : x ∉ L := by
      intro h
      rcases (hlm x).mp h with ht | ⟨j,hj,ht⟩
      · exact notMem_erase _ _ ht
      · exact Finset.disjoint_left.mp (hout j (mem_insert_of_mem hj)) ht hx
    have hpre : (x :: B).IsChain G.Adj := hbc.cons (by
      simpa [List.head?_eq_some_head hb] using hxb)
    refine ⟨(x :: B) ++ L,by simp,?_,?_,?_,rfl,?_⟩
    · apply List.nodup_append.mpr
      refine ⟨List.nodup_cons.mpr ⟨hxB,hbn⟩,hln,?_⟩
      intro u hu v hv he
      subst v
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hxL hv
      · exact hbl hu hv
    · apply append_chain hpre hlc
      intro h1 h2
      rw [List.getLast_cons hb,hlx]
      exact hbz
    · intro u
      simp only [List.mem_append,List.mem_cons,hbm,hlm,mem_erase,mem_insert]
      grind
    · rw [List.getLast_append_of_ne_nil _ hl]
      exact hly

private lemma passage (D S : Finset α) (hcl : G.IsClique (D : Set α)) (hds : Disjoint D S)
    (hsee : ∀ x ∈ S, ∃ u ∈ D, G.Adj x u)
    (hnb : ∀ d ∈ D, ∀ z, G.Adj d z → z ∈ D ∨ z ∈ S)
    (hcut : ∀ A R : Finset α, A ⊆ D → A.Nonempty → R ⊆ D ∪ S → Disjoint A R →
      (∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A ∨ w ∈ R) → S.card ≤ R.card)
    (x : α) (hx : x ∈ S) (y : α) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ B : List α, ∃ hb : B ≠ [], B.Nodup ∧ B.IsChain G.Adj ∧
      (∀ u, u ∈ B ↔ u ∈ D) ∧ G.Adj x (B.head hb) ∧ G.Adj (B.getLast hb) y := by
  classical
  obtain ⟨u,hu,hxu⟩ := hsee x hx
  obtain ⟨v,hv,hyv⟩ := hsee y hy
  by_cases he : D = {u}
  · have hvu : v = u := mem_singleton.mp (he ▸ hv)
    subst v
    exact ⟨[u],by simp,by simp,by simp,by simp [he],hxu,hyv.symm⟩
  obtain ⟨a,ha,b,hb,hab,hxa,hyb⟩ : ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ G.Adj x a ∧ G.Adj y b := by
    by_cases hne : u ≠ v
    · exact ⟨u,hu,v,hv,hne,hxu,hyv⟩
    push Not at hne; subst v
    by_contra! hno
    have hd : (D.erase u).Nonempty := by
      by_contra! h
      exact he (by simpa [h] using (insert_erase hu).symm)
    let R := insert u ((S.erase x).erase y)
    have hle := hcut (D.erase u) R (erase_subset _ _) hd
      (insert_subset (mem_union_left _ hu) (fun _ h =>
        mem_union_right _ (mem_of_mem_erase (mem_of_mem_erase h))))
      (by
        apply Finset.disjoint_left.mpr
        intro a ha hr
        rcases mem_insert.mp hr with rfl | hm
        · exact (ne_of_mem_erase ha) rfl
        · exact Finset.disjoint_left.mp hds (mem_of_mem_erase ha)
            (mem_of_mem_erase (mem_of_mem_erase hm)))
      (by
        intro a ha w haw
        by_cases hwu : w = u
        · exact .inr (hwu.symm ▸ mem_insert_self _ _)
        rcases hnb a (mem_of_mem_erase ha) w haw with hw | hw
        · exact .inl (mem_erase.mpr ⟨hwu,hw⟩)
        have hwx : w ≠ x := by
          intro heq; subst w
          exact hno a (mem_of_mem_erase ha) u hu (ne_of_mem_erase ha) haw.symm hyv
        have hwy : w ≠ y := by
          intro heq; subst w
          exact hno u hu a (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm hxu haw.symm
        exact .inr (mem_insert_of_mem (mem_erase.mpr ⟨hwy,mem_erase.mpr ⟨hwx,hw⟩⟩)))
    have hcard := card_insert_le u ((S.erase x).erase y)
    have hy' := mem_erase.mpr ⟨hxy.symm,hy⟩
    rw [card_erase_of_mem hy',card_erase_of_mem hx] at hcard
    have hs := card_pos.mpr (show (S.erase x).Nonempty from ⟨y,hy'⟩)
    rw [card_erase_of_mem hx] at hs
    unfold R at hle
    omega
  let B := a :: (((D.erase a).erase b).toList ++ [b])
  have hbn : B.Nodup := by
    simp [B,List.nodup_append,hab,Finset.nodup_toList]
    exact fun _ h _ _ => h
  have hbm : ∀ u, u ∈ B ↔ u ∈ D := by
    intro w
    simp only [B,List.mem_cons,List.mem_append,mem_toList,mem_erase]
    grind
  refine ⟨B,by simp [B],hbn,?_,hbm,hxa,?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    exact hcl ((hbm _).mp (List.getElem_mem _)) ((hbm _).mp (List.getElem_mem _))
      (fun h => by have := (List.Nodup.getElem_inj_iff hbn).mp h; omega)
  · simpa [B] using hyb.symm


private lemma stitch [Nonempty α] (S D : Finset α)
    (hsize : 2 ≤ S.card)
    (hmid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ L : List α, ∃ hl : L ≠ [], L.Nodup ∧ L.IsChain G.Adj ∧
        (∀ u, u ∈ L ↔ u ∉ D) ∧ L.head hl = x ∧ L.getLast hl = y)
    (hcover :
      (∃ (Q : List α) (hQ : Q ≠ []) (x : α), x ∈ S ∧ Q.Nodup ∧ Q.IsChain G.Adj ∧
        (∀ u, u ∈ Q ↔ u ∈ D) ∧ G.Adj x (Q.head hQ)) ∨
      (∃ (P Q : List α) (hp : P ≠ []) (hq : Q ≠ []) (x y : α),
        x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ P.Nodup ∧ Q.Nodup ∧
        P.IsChain G.Adj ∧ Q.IsChain G.Adj ∧ (∀ u, u ∈ P → u ∉ Q) ∧
        (∀ u, (u ∈ P ∨ u ∈ Q) ↔ u ∈ D) ∧ G.Adj x (P.head hp) ∧ G.Adj y (Q.head hq))) :
    HasHamiltonianPath G := by
  obtain ⟨P,Q,hp,x,y,hx,hy,hxy,hpn,hqn,hpc,hqc,hdis,hmem,hxp,hyq⟩ :
      ∃ (P Q : List α) (hp : P ≠ []) (x y : α), x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
        P.Nodup ∧ Q.Nodup ∧ P.IsChain G.Adj ∧ Q.IsChain G.Adj ∧
        (∀ u, u ∈ P → u ∉ Q) ∧ (∀ u, (u ∈ P ∨ u ∈ Q) ↔ u ∈ D) ∧
        G.Adj x (P.head hp) ∧ (∀ hq : Q ≠ [], G.Adj y (Q.head hq)) := by
    rcases hcover with ⟨P,hp,x,hx,hpn,hpc,hm,ha⟩ |
      ⟨P,Q,hp,hq,x,y,hx,hy,hxy,hpn,hqn,hpc,hqc,hd,hm,ha,hb⟩
    · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.erase x).card by rw [card_erase_of_mem hx]; omega)
      exact ⟨P,[],hp,x,y,hx,mem_of_mem_erase hy,(ne_of_mem_erase hy).symm,hpn,by simp,
        hpc,by simp,by simp,by simpa using hm,ha,fun he => (he rfl).elim⟩
    · exact ⟨P,Q,hp,x,y,hx,hy,hxy,hpn,hqn,hpc,hqc,hd,hm,ha,fun _ => hb⟩
  obtain ⟨L,hl,hln,hlc,hlm,hlx,hly⟩ := hmid x hx y hy hxy
  apply hasHamiltonianPath_of_chain ((P.reverse ++ L) ++ Q)
  · simp only [List.nodup_append,List.nodup_reverse,List.mem_reverse,List.mem_append]
    grind
  · apply append_chain
    · refine append_chain ?_ hlc ?_
      · exact List.isChain_reverse.mpr (hpc.imp fun _ _ h => h.symm)
      · intro h1 h2
        rw [List.getLast_reverse,hlx]
        exact hxp.symm
    · exact hqc
    · intro h1 h2
      rw [List.getLast_append_of_ne_nil _ hl,hly]
      exact hyq h2
  · intro u
    simp only [List.mem_append,List.mem_reverse,hlm]
    grind

end MinimumCut

/-- At a minimum cut with k components, the k attachments of each
component allow every pair of distinct cut vertices as terminals for
a clique. The possible non-clique supplies at most two end paths. -/
theorem wow199_traceable_of_minimum_cut_equality {α : Type*}
    [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G) (S : Finset α)
    (hs : S.card = vertexConnectivity G)
    (hc : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card) :
    HasHamiltonianPath G := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hn : Fintype.card H.ConnectedComponent = S.card := by
    rw [← Nat.card_eq_fintype_card]; exact hc
  have hsep : 2 ≤ Nat.card H.ConnectedComponent := by rw [Nat.card_eq_fintype_card,hn]; omega
  let D (c : H.ConnectedComponent) := univ.filter fun u =>
    ∃ hu : u ∉ S, H.connectedComponentMk ⟨u,hu⟩ = c
  have hmem : ∀ c u, u ∈ D c ↔ ∃ hu : u ∉ S, H.connectedComponentMk ⟨u,hu⟩ = c := by
    intro c u; simp [D]
  have hne (c) : (D c).Nonempty := by
    obtain ⟨u,hu⟩ := Quot.exists_rep c
    exact ⟨u.1,(hmem c _).mpr ⟨u.2,hu⟩⟩
  have hout (c) : Disjoint (D c) S :=
    Finset.disjoint_left.mpr fun u hu => ((hmem c u).mp hu).choose
  have hdis : ∀ c d, c ≠ d → Disjoint (D c) (D d) := by
    intro c d hcd
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨_,h1⟩ := (hmem _ _).mp hu
    obtain ⟨_,h2⟩ := (hmem _ _).mp hv
    exact hcd (h1.symm.trans h2)
  have hnb (c) : ∀ u ∈ D c, ∀ w, G.Adj u w → w ∈ D c ∨ w ∈ S := by
    intro u hu w huw
    by_cases hw : w ∈ S
    · exact .inr hw
    obtain ⟨hu',he⟩ := (hmem c u).mp hu
    have ha : H.Adj ⟨u,hu'⟩ ⟨w,hw⟩ := huw
    exact .inl ((hmem c _).mpr ⟨hw,(ConnectedComponent.sound ha.reachable).symm.trans he⟩)
  have hcut (c) : ∀ A R : Finset α, A ⊆ D c → A.Nonempty → R ⊆ D c ∪ S → Disjoint A R →
      (∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A ∨ w ∈ R) → S.card ≤ R.card := by
    intro A R ha hane hr had hclosed
    by_contra! hlt
    have hcon := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := R) (by omega)
    have : Nontrivial H.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨d,hd⟩ := exists_ne c
    obtain ⟨u,hu⟩ := hne d
    have hu' := Finset.disjoint_left.mp (hdis d c hd) hu
    have hur : u ∉ R := fun h => (mem_union.mp (hr h)).elim hu'
      (Finset.disjoint_left.mp (hout d) hu)
    obtain ⟨a,ha'⟩ := hane
    obtain ⟨p⟩ := hcon ⟨a,Finset.disjoint_left.mp had ha'⟩ ⟨u,hur⟩
    have hstay : ∀ {b z : ↥((R : Set α)ᶜ)}, (G.induce ((R : Set α)ᶜ)).Walk b z →
        b.1 ∈ A → z.1 ∈ A := by
      intro b z q
      induction q with
      | nil => exact id
      | @cons b y z h _ ih =>
        exact fun hb => ih ((hclosed b.1 hb y.1 h).resolve_right y.2)
    exact hu' (ha (hstay p ha'))
  have hall (x) (hx : x ∈ S) (c : H.ConnectedComponent) : c ∈ compNbhd G S x := by
    have hge := cgc_kappa_le_comp_deg G S hsep c
    rw [← hs] at hge
    have he := eq_of_subset_of_card_le (filter_subset _ _) hge
    exact mem_compNbhd.mpr (mem_filter.mp (he.symm ▸ hx : x ∈ S.filter (fun v => adjComp G S v c))).2
  have hsee (c) : ∀ x ∈ S, ∃ u ∈ D c, G.Adj x u := by
    intro x hx
    obtain ⟨u,hu,hxu⟩ := mem_compNbhd.mp (hall x hx c)
    exact ⟨u.1,(hmem _ _).mpr ⟨u.2,hu⟩,hxu⟩
  have hcard (x) (hx : x ∈ S) : (compNbhd G S x).card = S.card := by
    rw [eq_univ_of_forall (hall _ hx),card_univ]
    exact hn
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  have hnc := nonClique_component_nbhd_bound G hκ S x hx
  rw [hcard x hx] at hnc
  let bad := (compNbhd G S x).filter fun c =>
    ¬ G.IsClique {v : α | ∃ hv : v ∉ S, H.connectedComponentMk ⟨v,hv⟩ = c}
  have hbad : bad.card ≤ 1 := by change S.card + bad.card ≤ _ at hnc; omega
  obtain ⟨e,he⟩ : ∃ e : H.ConnectedComponent, ∀ c, c ≠ e → G.IsClique (D c : Set α) := by
    obtain ⟨e,he⟩ : ∃ e : H.ConnectedComponent, ∀ c ∈ bad, c = e := by
      by_cases hb : bad.Nonempty
      · obtain ⟨e,he⟩ := hb
        exact ⟨e,fun _ hc' => card_le_one_iff.mp hbad hc' he⟩
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card H.ConnectedComponent)
      exact ⟨e,fun c hc' => (hb ⟨c,hc'⟩).elim⟩
    refine ⟨e,fun c hce => ?_⟩
    have hgc : G.IsClique {v : α | ∃ hv : v ∉ S, H.connectedComponentMk ⟨v,hv⟩ = c} := by
      by_contra hno
      exact hce (he c (mem_filter.mpr ⟨hall x hx c,hno⟩))
    exact fun u hu v hv huv => hgc ((hmem _ _).mp hu) ((hmem _ _).mp hv) huv
  apply MinimumCut.stitch S (D e) (by omega)
  · intro a ha b hb hab
    let C := univ.erase e
    have hsize : S.card = C.card + 1 := by
      unfold C
      rw [card_erase_add_one (mem_univ e),card_univ,hn]
    obtain ⟨L,hl,hln,hlc,hlm,hla,hlb⟩ :=
      MinimumCut.through D hdis C S hsize (fun c _ => hout c)
        (fun c hc' => MinimumCut.passage _ _ (he c (ne_of_mem_erase hc')) (hout c)
          (hsee c) (hnb c) (hcut c)) a b ha hb (.inl hab)
    refine ⟨L,hl,hln,hlc,fun v => ?_,hla,hlb⟩
    rw [hlm]
    constructor
    · rintro (hv | ⟨c,hc',hv⟩)
      · exact fun h => Finset.disjoint_left.mp (hout e) h hv
      · exact Finset.disjoint_left.mp (hdis c e (ne_of_mem_erase hc')) hv
    · intro hv
      by_cases hs' : v ∈ S
      · exact .inl hs'
      have hvm := (hmem (H.connectedComponentMk ⟨v,hs'⟩) v).mpr ⟨hs',rfl⟩
      exact .inr ⟨_,mem_erase.mpr ⟨fun h => hv (h ▸ hvm),mem_univ _⟩,hvm⟩
  · have hcon : (G.induce (D e : Set α)).Connected := by
      let : Nonempty ↥(D e : Set α) := ⟨⟨_,(hne e).choose_spec⟩⟩
      constructor
      intro u v
      obtain ⟨hu,he1⟩ := (hmem e _).mp u.2
      obtain ⟨hv,he2⟩ := (hmem e _).mp v.2
      obtain ⟨p⟩ := ConnectedComponent.exact (he1.trans he2.symm)
      have hreach : ∀ {a b : ↥((S : Set α)ᶜ)}, H.Walk a b →
          ∀ ha : a.1 ∈ D e, ∃ hb : b.1 ∈ D e, (G.induce (D e : Set α)).Reachable
            ⟨a.1,ha⟩ ⟨b.1,hb⟩ := by
        intro a b q
        induction q with
        | nil => exact fun h => ⟨h,Reachable.refl _⟩
        | @cons a z b ha _ ih =>
          intro h
          have hz := (hnb e _ h _ ha).resolve_right z.2
          obtain ⟨hb,hr⟩ := ih hz
          exact ⟨hb,(Adj.reachable (show (G.induce (D e : Set α)).Adj ⟨a.1,h⟩ ⟨z.1,hz⟩ from ha)).trans hr⟩
      exact (hreach p u.2).choose_spec
    refine ak3_b_le_two_path_cover hk (hne e) hcon hs (hout e) (hnb e)
      (by rw [← hs]; exact hcut e) (hsee e) ?_
    intro a ha T ht htree
    have hle := universal_branch_weight_bound G hκ S a ha
    let w := compBranchWeight G S a
    have hT : T.card ≤ w e := by
      unfold w compBranchWeight
      apply le_csSup _ (show ∃ U : Finset α, U.card = T.card ∧ _ from
        ⟨T,rfl,fun v hv => (hmem e _).mp (ht hv),htree⟩)
      exact ⟨Fintype.card α,fun n ⟨U,hu,_⟩ => hu ▸ card_le_univ U⟩
    have hpos : ∀ c ∈ (compNbhd G S a).erase e, 1 ≤ w c := by
      intro c _
      obtain ⟨u,hu,hau⟩ := hsee c a ha
      unfold w compBranchWeight
      apply le_csSup _ (show ∃ U : Finset α, U.card = 1 ∧ _ from
        ⟨{u},card_singleton _,fun v hv => (hmem c v).mp ((mem_singleton.mp hv).symm ▸ hu),
          isTree_induce_star _ _ (by simpa using hau) (by
            intro b hb d hd hbd
            exact (hbd ((mem_singleton.mp hb).trans (mem_singleton.mp hd).symm)).elim)⟩)
      exact ⟨Fintype.card α,fun n ⟨U,hu',_⟩ => hu' ▸ card_le_univ U⟩
    have hsum := sum_le_sum hpos
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (hall a ha e),hcard a ha] at hsum
    change ∑ c ∈ compNbhd G S a, w c ≤ _ at hle
    rw [← add_sum_erase _ w (hall a ha e)] at hle
    omega

end WOW199
